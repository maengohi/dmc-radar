#!/usr/bin/env python3
"""DMC 3단지 84㎡ 실거래 감시기.

국토교통부_아파트 매매 실거래가 상세 자료(공공데이터포털) API만 사용한다.
- 매 실행마다 최근 몇 달치 계약월을 다시 조회해서, 새로 신고된 거래를 찾는다.
  (실거래 신고 기한이 계약 후 30일이라, 지난달 계약이 이번 주에 올라오는 일이 흔함)
- 새 거래가 있으면 텔레그램으로 알림 + 목표가/하락/신저가 판정.
- 결과는 data/trades.json 에 쌓이고, index.html 대시보드가 이걸 읽어 추이를 그린다.

외부 라이브러리 없이 파이썬 표준 라이브러리만 쓴다.
"""
import json
import os
import statistics
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONFIG_PATH = ROOT / "config.json"
DATA_DIR = ROOT / "data"
TRADES_PATH = DATA_DIR / "trades.json"
STATUS_PATH = DATA_DIR / "status.json"

API_URL = "https://apis.data.go.kr/1613000/RTMSDataSvcAptTradeDev/getRTMSDataSvcAptTradeDev"
KST = timezone(timedelta(hours=9))

SERVICE_KEY = os.environ.get("DATA_GO_KR_KEY", "").strip()
TG_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TG_CHAT = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
MOCK_DIR = os.environ.get("MOCK_DIR", "").strip()  # 테스트용: {YYYYMM}.xml 파일을 API 대신 읽음
FORCE_FULL = os.environ.get("FULL_REFRESH", "").strip() == "1"
NOW = datetime.fromisoformat(os.environ["FAKE_NOW"]) if os.environ.get("FAKE_NOW") else datetime.now(KST)


# ───────────────────────── 유틸 ─────────────────────────
def won(manwon: int) -> str:
    """만원 단위 정수 → '14억 5,000만' 형태."""
    eok, man = divmod(int(manwon), 10000)
    if eok and man:
        return f"{eok}억 {man:,}만"
    if eok:
        return f"{eok}억"
    return f"{man:,}만"


def signed_won(diff: int) -> str:
    if diff == 0:
        return "±0"
    return ("+" if diff > 0 else "−") + won(abs(diff))


def ym_list(start: str, end: str):
    y, m = map(int, start.split("-"))
    ey, em = map(int, end.split("-"))
    out = []
    while (y, m) <= (ey, em):
        out.append(f"{y:04d}{m:02d}")
        m += 1
        if m == 13:
            y, m = y + 1, 1
    return out


def months_back(n: int):
    """이번 달 포함 최근 n개월 (YYYYMM)."""
    y, m = NOW.year, NOW.month
    out = []
    for _ in range(n):
        out.append(f"{y:04d}{m:02d}")
        m -= 1
        if m == 0:
            y, m = y - 1, 12
    return sorted(out)


def shift_date(iso: str, months: int) -> str:
    y, m, d = map(int, iso.split("-"))
    m -= months
    while m <= 0:
        y, m = y - 1, m + 12
    while m > 12:
        y, m = y + 1, m - 12
    return f"{y:04d}-{m:02d}-{min(d, 28):02d}"


def norm(s: str) -> str:
    return "".join((s or "").split())


# ───────────────────────── API ─────────────────────────
class ApiError(Exception):
    pass


def fetch_xml(deal_ymd: str, page: int, lawd_cd: str) -> str:
    if MOCK_DIR:
        p = Path(MOCK_DIR) / f"{deal_ymd}.xml"
        if page > 1 or not p.exists():
            return "<response><header><resultCode>000</resultCode></header><body><items/><totalCount>0</totalCount></body></response>"
        return p.read_text(encoding="utf-8")

    if not SERVICE_KEY:
        raise ApiError("DATA_GO_KR_KEY 시크릿이 비어 있음")
    # 포털의 'Encoding' 키(이미 % 인코딩됨)와 'Decoding' 키 둘 다 받아준다.
    key = SERVICE_KEY if "%" in SERVICE_KEY else urllib.parse.quote(SERVICE_KEY, safe="")
    url = (f"{API_URL}?serviceKey={key}&LAWD_CD={lawd_cd}&DEAL_YMD={deal_ymd}"
           f"&pageNo={page}&numOfRows=1000")
    last = None
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as r:
                return r.read().decode("utf-8")
        except Exception as e:  # 네트워크 일시 오류는 재시도
            last = e
            time.sleep(3 * (attempt + 1))
    raise ApiError(f"{deal_ymd} 조회 실패: {last}")


def fetch_month(deal_ymd: str, lawd_cd: str):
    items, page = [], 1
    while True:
        text = fetch_xml(deal_ymd, page, lawd_cd)
        try:
            root = ET.fromstring(text)
        except ET.ParseError:
            raise ApiError(f"{deal_ymd} 응답이 XML이 아님: {text[:200]}")
        if root.tag == "OpenAPI_ServiceResponse":
            msg = root.findtext(".//returnAuthMsg") or root.findtext(".//errMsg") or "알 수 없는 오류"
            raise ApiError(f"API 인증/권한 오류: {msg}")
        code = (root.findtext(".//header/resultCode") or "").strip()
        if code not in ("00", "000"):
            raise ApiError(f"API 오류 {code}: {root.findtext('.//header/resultMsg')}")
        page_items = root.findall(".//items/item")
        for it in page_items:
            items.append({c.tag: (c.text or "").strip() for c in it})
        total = int((root.findtext(".//body/totalCount") or "0").strip() or 0)
        if len(items) >= total or not page_items:
            return items
        page += 1
        time.sleep(0.3)


# ───────────────────────── 변환/필터 ─────────────────────────
def match_complex(apt_nm: str, complexes):
    n = norm(apt_nm)
    for c in complexes:
        if any(norm(k) in n for k in c["match"]) and not any(norm(x) in n for x in c.get("exclude", [])):
            return c
    return None


def to_records(raw_items, cfg):
    """API 원본 → 3단지·84㎡ 레코드. 같은 날·층·가격 중복은 #n으로 구분."""
    out, seen = [], {}
    names = {}
    for it in raw_items:
        c = match_complex(it.get("aptNm", ""), cfg["complexes"])
        if not c:
            continue
        names.setdefault(c["id"], set()).add(it.get("aptNm", ""))
        try:
            area = float(it.get("excluUseAr") or 0)
        except ValueError:
            continue
        if not (cfg["area_min"] <= area < cfg["area_max"]):
            continue
        price = int((it.get("dealAmount") or "0").replace(",", ""))
        date = f"{int(it['dealYear']):04d}-{int(it['dealMonth']):02d}-{int(it['dealDay']):02d}"
        floor = (it.get("floor") or "").strip()
        base = f"{c['id']}|{area:.2f}|{date}|{floor}|{price}"
        n = seen.get(base, 0)
        seen[base] = n + 1
        cdeal = (it.get("cdealType") or "").strip()
        out.append({
            "key": f"{base}#{n}",
            "complex": c["id"],
            "aptNm": it.get("aptNm", ""),
            "area": round(area, 2),
            "floor": floor,
            "price": price,
            "date": date,
            "dealingGbn": it.get("dealingGbn", ""),
            "cancelled": bool(cdeal),
            "cancelDate": it.get("cdealDay", ""),
            "rgstDate": it.get("rgstDate", ""),
            "aptDong": it.get("aptDong", ""),
        })
    return out, names


# ───────────────────────── 판정 ─────────────────────────
def is_base(t):
    return not t.get("cancelled") and not t.get("removed") and t.get("dealingGbn") != "직거래"


def is_valid(t):
    """시세 판단에 쓰는 거래: 해제·삭제·직거래·이상거래 제외."""
    return is_base(t) and not t.get("outlier")


def mark_outliers(trades, cfg):
    """앞뒤 6개월 같은 단지 거래 중앙값보다 outlier_pct% 넘게 싼 거래 → 지분·특수관계 등 이상거래 의심."""
    pct = float(cfg.get("outlier_pct", 25)) / 100
    base = [t for t in trades if is_base(t)]
    for t in trades:
        t.pop("outlier", None)
        if not is_base(t):
            continue
        lo, hi = shift_date(t["date"], 6), shift_date(t["date"], -6)
        w = [o["price"] for o in base if o["complex"] == t["complex"] and o["key"] != t["key"] and lo <= o["date"] <= hi]
        if len(w) >= 4 and t["price"] < statistics.median(w) * (1 - pct):
            t["outlier"] = True


def context_for(t, trades, cfg, comp):
    others = [o for o in trades if o["complex"] == t["complex"] and o["key"] != t["key"] and is_valid(o)
              and o["date"] <= t["date"]]
    others.sort(key=lambda o: o["date"])
    ctx = {"prev": others[-1] if others else None}
    lo6 = shift_date(t["date"], int(cfg["drop_lookback_months"]))
    lo12 = shift_date(t["date"], int(cfg["low_lookback_months"]))
    w6 = [o["price"] for o in others if o["date"] >= lo6]
    w12 = [o["price"] for o in others if o["date"] >= lo12]
    ctx["median6"] = int(statistics.median(w6)) if w6 else None
    ctx["n6"] = len(w6)
    ctx["min12"] = min(w12) if w12 else None

    flags = []
    # 목표가는 이상거래 의심이어도 무조건 알림 (경고 문구만 붙음)
    if t.get("dealingGbn") != "직거래" and comp.get("target_price") and t["price"] < comp["target_price"]:
        flags.append("target")
    elif (t.get("dealingGbn") != "직거래" and not t.get("outlier")
          and comp.get("watch_price") and t["price"] < comp["watch_price"]):
        flags.append("watch")
    if t.get("dealingGbn") != "직거래" and not t.get("outlier"):
        if ctx["median6"] and t["price"] <= ctx["median6"] * (1 - cfg["drop_alert_pct"] / 100):
            flags.append("drop")
        if ctx["min12"] is not None and len(w12) >= 3 and t["price"] < ctx["min12"]:
            flags.append("low")
    ctx["flags"] = flags
    return ctx


def format_trade_msg(t, ctx, comp, cfg):
    flags = ctx["flags"]
    if "target" in flags:
        head = f"🚨 <b>목표가 진입 · {comp['name']}</b>"
    elif "watch" in flags:
        head = f"🟡 <b>사정권 접근 · {comp['name']}</b>"
    elif flags:
        head = f"📉 <b>하락 신호 · {comp['name']}</b>"
    else:
        head = f"🏠 <b>새 실거래 · {comp['name']}</b>"
    lines = [head,
             f"전용 {t['area']}㎡ · {t['floor']}층",
             f"💰 <b>{won(t['price'])}</b>  (계약 {t['date'].replace('-', '.')})"]
    if ctx["prev"]:
        p = ctx["prev"]
        lines.append(f"직전 거래 {won(p['price'])} ({p['date'][2:].replace('-', '.')}) 대비 {signed_won(t['price'] - p['price'])}")
    if ctx["median6"]:
        pct = (t["price"] / ctx["median6"] - 1) * 100
        lines.append(f"최근 {cfg['drop_lookback_months']}개월 중앙값 {won(ctx['median6'])} 대비 {pct:+.1f}% ({ctx['n6']}건 기준)")
    tags = []
    if "target" in flags:
        tags.append(f"🎯 {comp.get('target_label', '목표가')}")
    if "watch" in flags:
        tags.append(f"🟡 {comp.get('watch_label', '사정권 접근')}")
    if "drop" in flags:
        tags.append(f"↘︎ 중앙값 대비 {cfg['drop_alert_pct']:.0f}%↓")
    if "low" in flags:
        tags.append(f"📉 {cfg['low_lookback_months']}개월 신저가")
    if tags:
        lines.append(" · ".join(tags))
    if t.get("dealingGbn") == "직거래":
        lines.append("⚠️ 직거래 — 가족 간 거래일 수 있어 시세 판단에선 제외")
    if t.get("outlier"):
        lines.append(f"⚠️ 시세보다 {cfg.get('outlier_pct', 25):.0f}% 넘게 낮음 — 지분 거래·특수관계 등 이상거래일 수 있음 (하락·신저가 판정에선 제외, 목표가 알림은 그대로)")
    if t.get("correction"):
        lines.append("ℹ️ 기존 신고가 정정된 건일 수 있음")
    return "\n".join(lines)


# ───────────────────────── 텔레그램 ─────────────────────────
TG_ID_PATH = DATA_DIR / "telegram.json"


def resolve_chat_id():
    """TELEGRAM_CHAT_ID 시크릿이 없으면, 봇에게 온 최근 메시지(/start 등)에서 chat id를 찾아 저장."""
    global TG_CHAT
    if TG_CHAT or not TG_TOKEN:
        return
    saved = load_json(TG_ID_PATH, {})
    if saved.get("chat_id"):
        TG_CHAT = str(saved["chat_id"])
        return
    try:
        with urllib.request.urlopen(f"https://api.telegram.org/bot{TG_TOKEN}/getUpdates", timeout=20) as r:
            res = json.loads(r.read().decode())
        for u in reversed(res.get("result", [])):
            msg = u.get("message") or u.get("edited_message") or {}
            chat = msg.get("chat") or {}
            if chat.get("type") == "private" and chat.get("id"):
                TG_CHAT = str(chat["id"])
                DATA_DIR.mkdir(exist_ok=True)
                TG_ID_PATH.write_text(json.dumps({"chat_id": chat["id"]}), encoding="utf-8")
                return
    except Exception as e:
        print(f"chat id 조회 실패: {e}", file=sys.stderr)
    print("텔레그램 chat id를 못 찾음 — 봇에게 아무 메시지나 보낸 뒤 다시 실행해줘.", file=sys.stderr)


def send(text: str):
    if not (TG_TOKEN and TG_CHAT):
        print("─" * 40 + "\n[텔레그램 미설정 · 출력만]\n" + text)
        return
    data = urllib.parse.urlencode({
        "chat_id": TG_CHAT, "text": text, "parse_mode": "HTML",
        "disable_web_page_preview": "true",
    }).encode()
    url = f"https://api.telegram.org/bot{TG_TOKEN}/sendMessage"
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, data=data, timeout=20) as r:
                if r.status == 200:
                    return
        except Exception as e:
            print(f"텔레그램 전송 실패({attempt + 1}): {e}", file=sys.stderr)
            time.sleep(2)


# ───────────────────────── 메인 ─────────────────────────
def load_json(p, default):
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default


def main():
    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    resolve_chat_id()
    comps = {c["id"]: c for c in cfg["complexes"]}
    store = load_json(TRADES_PATH, {"trades": [], "names": {}})
    trades = {t["key"]: t for t in store["trades"]}
    initial = not trades

    this_month = NOW.strftime("%Y-%m")
    if initial or FORCE_FULL:
        months = ym_list(cfg["backfill_from"], this_month)
    elif NOW.weekday() == 6 and NOW.hour < 12:
        months = months_back(12)  # 일요일 아침: 지난 1년치 재조회 → 늦은 해제·정정 반영
    else:
        months = months_back(int(cfg["recent_months"]))

    now_iso = NOW.isoformat(timespec="seconds")
    status = {"lastRun": now_iso, "months": [months[0], months[-1]], "ok": False}
    new_trades, all_names = [], {k: set(v) for k, v in store.get("names", {}).items()}

    try:
        for ym in months:
            raw = fetch_month(ym, cfg["lawd_cd"])
            recs, names = to_records(raw, cfg)
            for k, v in names.items():
                all_names.setdefault(k, set()).update(v)
            prefix = f"{ym[:4]}-{ym[4:]}"
            fetched = {r["key"]: r for r in recs}
            # 이번 조회에서 사라진 기존 건 → removed 표시 (신고 정정/삭제)
            vanished = []
            for k, t in trades.items():
                if t["date"].startswith(prefix) and k not in fetched and not t.get("removed"):
                    t["removed"] = True
                    vanished.append(t)
            for k, r in fetched.items():
                if k in trades:
                    old = trades[k]
                    old.pop("removed", None)
                    if r["cancelled"] and not old.get("cancelled"):
                        old["cancelledSeen"] = now_iso
                    for f in ("cancelled", "cancelDate", "rgstDate", "aptDong", "dealingGbn"):
                        old[f] = r[f]
                else:
                    r["firstSeen"] = now_iso
                    if any(v["complex"] == r["complex"] and v["date"] == r["date"] and v["floor"] == r["floor"]
                           for v in vanished):
                        r["correction"] = True
                    trades[k] = r
                    if not initial and not r["cancelled"]:
                        new_trades.append(r)
            time.sleep(0.2)
    except ApiError as e:
        status["error"] = str(e)
        prev_status = load_json(STATUS_PATH, {})
        status["lastSuccess"] = prev_status.get("lastSuccess")
        DATA_DIR.mkdir(exist_ok=True)
        STATUS_PATH.write_text(json.dumps(status, ensure_ascii=False, indent=1), encoding="utf-8")
        # 같은 오류로 하루 두 번 시끄럽지 않게, 오류 내용이 바뀌었을 때만 알림
        if prev_status.get("error") != status["error"]:
            send(f"⚠️ <b>실거래 감시기 조회 실패</b>\n{e}\n(API 키 만료·포털 점검일 수 있음)")
        print(e, file=sys.stderr)
        sys.exit(1)

    all_list = sorted(trades.values(), key=lambda t: (t["date"], t["complex"], t["key"]))
    # config에서 제외 규칙이 바뀌었을 수 있으니 매번 다시 걸러냄
    all_list = [t for t in all_list if (match_complex(t.get("aptNm", ""), cfg["complexes"]) or {}).get("id") == t["complex"]]
    mark_outliers(all_list, cfg)
    kept = {t["key"] for t in all_list}
    new_trades = [t for t in new_trades if t["key"] in kept]

    meta = load_json(TG_ID_PATH, {})
    if initial or (TG_CHAT and not meta.get("welcomed")):
        lines = ["✅ <b>DMC 실거래 감시기 세팅 완료</b>",
                 f"{cfg['backfill_from'].replace('-', '.')}~ 전용 {cfg['area_min']:.0f}~{cfg['area_max']:.0f}㎡ 매매 {len(all_list)}건 수집", ""]
        for cid, c in comps.items():
            mine = [t for t in all_list if t["complex"] == cid and is_valid(t)]
            nm = ", ".join(sorted({t["aptNm"] for t in all_list if t["complex"] == cid})) or "데이터에서 이름을 못 찾음 — config 확인 필요"
            if mine:
                last = mine[-1]
                ctx = context_for(last, all_list, cfg, c)
                med = f" · 6개월 중앙값 {won(ctx['median6'])}" if ctx["median6"] else ""
                lines.append(f"<b>{c['name']}</b> ({nm})\n최근 {won(last['price'])} ({last['date'].replace('-', '.')}, {last['floor']}층){med}")
            else:
                lines.append(f"<b>{c['name']}</b> ({nm})\n해당 기간 84㎡ 거래 없음")
        lines += ["", "이제부터 새 신고가 뜨면 바로 알려줄게."]
        send("\n".join(lines))
        if TG_CHAT:
            DATA_DIR.mkdir(exist_ok=True)
            TG_ID_PATH.write_text(json.dumps({"chat_id": int(TG_CHAT), "welcomed": True}), encoding="utf-8")
    if not initial and new_trades is not None:
        new_trades.sort(key=lambda t: t["date"])
        if len(new_trades) > 8:
            send(f"🏠 <b>새 실거래 {len(new_trades)}건</b> — 목표가·하락 신호 건만 따로 보낼게.")
        for t in new_trades:
            comp = comps[t["complex"]]
            ctx = context_for(t, all_list, cfg, comp)
            t["flags"] = ctx["flags"]
            if len(new_trades) <= 8 or ctx["flags"]:
                send(format_trade_msg(t, ctx, comp, cfg))

    DATA_DIR.mkdir(exist_ok=True)
    out = {
        "updated": now_iso,
        "lawd": cfg["lawd_name"],
        "area": [cfg["area_min"], cfg["area_max"]],
        "complexes": [{k: c.get(k) for k in ("id", "name", "target_price", "target_label")} for c in cfg["complexes"]],
        "names": {cid: sorted({t["aptNm"] for t in all_list if t["complex"] == cid}) for cid in comps},
        "trades": all_list,
    }
    TRADES_PATH.write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    status.update({"ok": True, "lastSuccess": now_iso, "newCount": len(new_trades), "total": len(all_list)})
    STATUS_PATH.write_text(json.dumps(status, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"완료: 조회 {len(months)}개월, 신규 {len(new_trades)}건, 누적 {len(all_list)}건")


if __name__ == "__main__":
    main()
