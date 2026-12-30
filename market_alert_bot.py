import os
import sys
import csv
import time
import ctypes
import sqlite3
import logging
import argparse
from datetime import datetime, timezone, timedelta
from zoneinfo import ZoneInfo
import numpy as np
import pandas as pd
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
import yfinance as yf
import feedparser
from transformers import pipeline

# ---------------- CONFIGURATION ----------------
NTFY_TOPIC = os.environ.get("NTFY_TOPIC", "your_secret_ntfy_topic_here")
SCAN_INTERVAL_MINUTES = 15       # Runs a full scan every 15 minutes (local loop mode)
CRYPTO_INTERVAL = "15m"          # Binance interval: 15m, 1h, 4h
MARKET_INTERVAL = "15m"          # yfinance interval for NSE, US, Indices: 15m, 1h, 1d
TOP_CRYPTO_COUNT = 30            # Top N USDT pairs by 24h volume

# Balanced + Mega-Breakout Thresholds
VOLUME_MULTIPLIER = 1.8          # Standard: Volume >= 1.8x 20-period average
ATR_BODY_MULTIPLIER = 1.1        # Standard: Candle body >= 1.1x ATR
MIN_NEWS_SCORE = 0.10            # FinBERT sentiment threshold (+0.10 bullish / -0.10 bearish)

# Mega-Breakout Bypass (fires even if FinBERT news is neutral)
MEGA_VOLUME_MULTIPLIER = 3.5     # Volume >= 3.5x 20-period average
MEGA_ATR_BODY_MULTIPLIER = 1.8   # Candle body >= 1.8x ATR
REQUIRE_SQUEEZE_RELEASE = False  # True = only alert on fresh squeeze fire

FORCE_SCAN_ALL = False           # True = ignore market-hours checks for testing
FALLBACK_USDT_INR = 88.0         # Used only if both live rate APIs fail

COOLDOWN_HOURS = 4               # Minimum hours between alerts per ticker
COOLDOWN_DB = "alert_cooldowns.db"
JOURNAL_CSV = "trade_journal.csv"

IST = timezone(timedelta(hours=5, minutes=30))
US_EASTERN = ZoneInfo("America/New_York")

STABLECOINS = {
    "USDCUSDT", "FDUSDUSDT", "TUSDUSDT", "USDPUSDT", "BUSDUSDT",
    "DAIUSDT", "EURUSDT", "USDEUSDT", "USD1USDT", "XUSDUSDT"
}

NIFTY_50 = [
    "ADANIENT.NS", "ADANIPORTS.NS", "APOLLOHOSP.NS", "ASIANPAINT.NS", "AXISBANK.NS",
    "BAJAJ-AUTO.NS", "BAJFINANCE.NS", "BAJAJFINSV.NS", "BEL.NS", "BPCL.NS",
    "BHARTIARTL.NS", "BRITANNIA.NS", "CIPLA.NS", "COALINDIA.NS", "DRREDDY.NS",
    "EICHERMOT.NS", "GRASIM.NS", "HCLTECH.NS", "HDFCBANK.NS", "HDFCLIFE.NS",
    "HEROMOTOCO.NS", "HINDALCO.NS", "HINDUNILVR.NS", "ICICIBANK.NS", "INDUSINDBK.NS",
    "INFY.NS", "ITC.NS", "JSWSTEEL.NS", "KOTAKBANK.NS", "LT.NS",
    "M&M.NS", "MARUTI.NS", "NESTLEIND.NS", "NTPC.NS", "ONGC.NS",
    "POWERGRID.NS", "RELIANCE.NS", "SBILIFE.NS", "SBIN.NS", "SHRIRAMFIN.NS",
    "SUNPHARMA.NS", "TATACONSUM.NS", "TATAMOTORS.NS", "TATASTEEL.NS", "TCS.NS",
    "TECHM.NS", "TITAN.NS", "TRENT.NS", "ULTRACEMCO.NS", "WIPRO.NS"
]

US_TOP_STOCKS = [
    "AAPL", "MSFT", "NVDA", "AMZN", "GOOGL", "META", "TSLA", "AVGO",
    "LLY", "JPM", "V", "MA", "WMT", "XOM", "UNH", "ORCL",
    "NFLX", "AMD", "COST", "HD"
]

GLOBAL_INDICES = {
    "^GSPC": "S&P 500",
    "^IXIC": "Nasdaq",
    "^DJI": "Dow Jones",
    "^NSEI": "Nifty 50 Index",
    "^BSESN": "Sensex",
    "GC=F": "Gold Futures",
    "SI=F": "Silver Futures",
    "CL=F": "Crude Oil",
}

NEWS_FEEDS = {
    "GLOBAL_MACRO": [
        "https://feeds.finance.yahoo.com/rss/2.0/headline?s=^GSPC,^IXIC,GC=F&region=US&lang=en-US",
        "https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=10000664",
    ],
    "CRYPTO": [
        "https://www.coindesk.com/arc/outboundfeeds/rss/",
        "https://cointelegraph.com/rss",
    ],
    "INDIA_NSE": [
        "https://economictimes.indiatimes.com/markets/rssfeeds/1977021501.cms",
    ],
    "US_MARKETS": [
        "https://feeds.finance.yahoo.com/rss/2.0/headline?s=AAPL,NVDA,MSFT,TSLA&region=US&lang=en-US",
        "https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=15839135",
    ],
    "GLOBAL_INDICES": [
        "https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=100727362",
    ],
}

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")

# ---------------- WINDOWS SLEEP PREVENTION ----------------
def prevent_windows_sleep(enable: bool = True):
    """Keeps Windows awake (screen can turn off, system won't sleep) while bot runs."""
    if sys.platform != "win32":
        return
    ES_CONTINUOUS = 0x80000000
    ES_SYSTEM_REQUIRED = 0x00000001
    flags = (ES_CONTINUOUS | ES_SYSTEM_REQUIRED) if enable else ES_CONTINUOUS
    ctypes.windll.kernel32.SetThreadExecutionState(flags)

# ---------------- HTTP SESSION WITH RETRIES ----------------
def get_session() -> requests.Session:
    session = requests.Session()
    retries = Retry(
        total=3,
        backoff_factor=1.5,
        status_forcelist=[429, 500, 502, 503, 504],
        allowed_methods=["GET", "POST"]
    )
    adapter = HTTPAdapter(max_retries=retries)
    session.mount("https://", adapter)
    session.mount("http://", adapter)
    return session

SESSION = get_session()

# ---------------- FINBERT NEWS SENTIMENT ENGINE ----------------
_FINBERT = None

def get_finbert():
    global _FINBERT
    if _FINBERT is None:
        logging.info("Loading ProsusAI/finbert model...")
        _FINBERT = pipeline(
            "text-classification",
            model="ProsusAI/finbert",
            top_k=None,
            truncation=True,
            max_length=512
        )
    return _FINBERT

def get_market_news_sentiment(category: str) -> tuple[float, str]:
    """Scores RSS headlines with FinBERT and returns (avg_score, highest_impact_headline)."""
    urls = NEWS_FEEDS.get("GLOBAL_MACRO", []) + NEWS_FEEDS.get(category, [])
    headlines = []

    for url in urls:
        try:
            feed = feedparser.parse(url)
            for entry in feed.entries[:10]:
                title = entry.get("title", "").strip()
                if title:
                    headlines.append(title)
        except Exception as e:
            logging.warning(f"News feed error ({url}): {e}")

    if not headlines:
        return 0.0, "No major headline"

    headlines = list(dict.fromkeys(headlines))
    classifier = get_finbert()
    results = classifier(headlines, batch_size=16)

    scores = []
    best_headline = headlines[0]
    max_impact = 0.0

    for title, label_scores in zip(headlines, results):
        prob_map = {item["label"].lower(): item["score"] for item in label_scores}
        score = prob_map.get("positive", 0.0) - prob_map.get("negative", 0.0)
        scores.append(score)

        if abs(score) > max_impact:
            max_impact = abs(score)
            best_headline = title

    avg_score = float(np.mean(scores))
    logging.info(f"FinBERT [{category}] avg score: {avg_score:+.3f} | Top: {best_headline[:80]}")
    return avg_score, best_headline

# ---------------- CSV TRADE JOURNAL LOGGER ----------------
JOURNAL_HEADERS = [
    "timestamp_ist", "market", "symbol", "signal", "currency",
    "entry_price", "stop_loss", "target",
    "entry_inr", "sl_inr", "target_inr",
    "rsi", "vol_ratio", "sqzmom", "sqz_status", "news_score", "headline"
]

def log_trade_journal(
    market: str, symbol: str, signal: str, currency: str,
    entry: float, sl: float, target: float,
    rsi: float, vol_ratio: float, sqzmom: float, sqz_status: str,
    news_score: float, headline: str, usdt_inr: float | None = None
):
    file_exists = os.path.isfile(JOURNAL_CSV) and os.path.getsize(JOURNAL_CSV) > 0
    ts_ist = datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST")

    if currency == "$" and usdt_inr:
        entry_inr = round(entry * usdt_inr, 4)
        sl_inr = round(sl * usdt_inr, 4)
        target_inr = round(target * usdt_inr, 4)
    elif currency == "₹":
        entry_inr = round(entry, 2)
        sl_inr = round(sl, 2)
        target_inr = round(target, 2)
    else:
        entry_inr = sl_inr = target_inr = ""

    row = [
        ts_ist, market, symbol, signal, currency,
        round(entry, 6), round(sl, 6), round(target, 6),
        entry_inr, sl_inr, target_inr,
        round(rsi, 2), round(vol_ratio, 2), round(sqzmom, 6),
        sqz_status, round(news_score, 3), headline[:120]
    ]

    try:
        with open(JOURNAL_CSV, mode="a", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            if not file_exists:
                writer.writerow(JOURNAL_HEADERS)
            writer.writerow(row)
        logging.info(f"Logged {signal} alert for {symbol} to {JOURNAL_CSV}")
    except Exception as e:
        logging.error(f"Failed to write trade journal: {e}")

# ---------------- SQLITE COOLDOWN TRACKER ----------------
def init_db():
    with sqlite3.connect(COOLDOWN_DB) as conn:
        conn.execute("""
            CREATE TABLE IF NOT EXISTS alert_history (
                symbol TEXT PRIMARY KEY,
                signal_type TEXT NOT NULL,
                last_alert_ts REAL NOT NULL
            )
        """)

def is_on_cooldown(symbol: str) -> bool:
    cutoff = time.time() - (COOLDOWN_HOURS * 3600)
    with sqlite3.connect(COOLDOWN_DB) as conn:
        row = conn.execute(
            "SELECT last_alert_ts FROM alert_history WHERE symbol = ?",
            (symbol,)
        ).fetchone()
    return row is not None and row[0] > cutoff

def record_alert(symbol: str, signal_type: str):
    with sqlite3.connect(COOLDOWN_DB) as conn:
        conn.execute("""
            INSERT INTO alert_history (symbol, signal_type, last_alert_ts)
            VALUES (?, ?, ?)
            ON CONFLICT(symbol) DO UPDATE SET
                signal_type = excluded.signal_type,
                last_alert_ts = excluded.last_alert_ts
        """, (symbol, signal_type, time.time()))

# ---------------- LIVE USDT/INR RATE & FORMATTING ----------------
def get_usdt_inr_rate() -> float:
    try:
        resp = SESSION.get("https://api.coindcx.com/exchange/ticker", timeout=10)
        resp.raise_for_status()
        for item in resp.json():
            if item.get("market") == "USDTINR":
                rate = float(item["last_price"])
                logging.info(f"Live USDT/INR rate (CoinDCX): ₹{rate:.2f}")
                return rate
    except Exception as e:
        logging.warning(f"CoinDCX USDT/INR fetch failed: {e}")

    try:
        resp = SESSION.get("https://open.er-api.com/v6/latest/USD", timeout=10)
        resp.raise_for_status()
        rate = float(resp.json()["rates"]["INR"])
        logging.info(f"Live USD/INR fallback rate: ₹{rate:.2f}")
        return rate
    except Exception as e:
        logging.warning(f"Spot USD/INR fetch failed: {e}")

    logging.warning(f"Using fallback USDT/INR rate: ₹{FALLBACK_USDT_INR:.2f}")
    return FALLBACK_USDT_INR

def fmt_price(amount: float, currency: str, usdt_inr: float | None = None) -> str:
    decimals = 4 if amount < 1 else 2
    if currency == "$" and usdt_inr:
        inr_val = amount * usdt_inr
        inr_decimals = 4 if inr_val < 1 else 2
        return f"${amount:,.{decimals}f} (₹{inr_val:,.{inr_decimals}f})"
    return f"{currency}{amount:,.{decimals}f}"

# ---------------- NTFY ALERT ----------------
def send_ntfy(title: str, message: str, priority: str = "high", tags: str = "chart_with_upwards_trend") -> bool:
    url = f"https://ntfy.sh/{NTFY_TOPIC}"
    headers = {"Title": title, "Priority": priority, "Tags": tags}
    try:
        resp = SESSION.post(url, data=message.encode("utf-8"), headers=headers, timeout=10)
        resp.raise_for_status()
        logging.info(f"Alert sent: {title}")
        return True
    except Exception as e:
        logging.error(f"Failed to send ntfy alert: {e}")
        return False

# ---------------- LAZYBEAR SQZMOM_LB HELPER ----------------
def add_sqzmom_lb(df: pd.DataFrame, bb_len: int = 20, bb_mult: float = 2.0,
                  kc_len: int = 20, kc_mult: float = 1.5) -> pd.DataFrame:
    basis = df["close"].rolling(bb_len).mean()
    dev = bb_mult * df["close"].rolling(bb_len).std(ddof=0)
    upper_bb = basis + dev
    lower_bb = basis - dev

    tr = pd.concat([
        df["high"] - df["low"],
        (df["high"] - df["close"].shift()).abs(),
        (df["low"] - df["close"].shift()).abs()
    ], axis=1).max(axis=1)
    kc_ma = df["close"].rolling(kc_len).mean()
    range_ma = tr.rolling(kc_len).mean()
    upper_kc = kc_ma + range_ma * kc_mult
    lower_kc = kc_ma - range_ma * kc_mult

    df["sqz_on"] = (lower_bb > lower_kc) & (upper_bb < upper_kc)
    df["sqz_off"] = (lower_bb < lower_kc) & (upper_bb > upper_kc)

    highest_h = df["high"].rolling(kc_len).max()
    lowest_l = df["low"].rolling(kc_len).min()
    mid = ((highest_h + lowest_l) / 2.0 + kc_ma) / 2.0
    mom_src = df["close"] - mid

    x = np.arange(kc_len)
    def linreg_last(y):
        slope, intercept = np.polyfit(x, y, 1)
        return intercept + slope * (kc_len - 1)

    df["sqz_val"] = mom_src.rolling(kc_len).apply(linreg_last, raw=True)
    return df

# ---------------- INDICATORS & SIGNAL LOGIC ----------------
def compute_indicators(df: pd.DataFrame) -> pd.DataFrame:
    df = df.copy()
    df["ema50"] = df["close"].ewm(span=50, adjust=False).mean()
    df["ema200"] = df["close"].ewm(span=200, adjust=False).mean()

    delta = df["close"].diff()
    gain = delta.clip(lower=0).ewm(alpha=1/14, adjust=False).mean()
    loss = (-delta.clip(upper=0)).ewm(alpha=1/14, adjust=False).mean()
    rs = gain / loss.replace(0, np.nan)
    df["rsi"] = 100 - (100 / (1 + rs))

    ema12 = df["close"].ewm(span=12, adjust=False).mean()
    ema26 = df["close"].ewm(span=26, adjust=False).mean()
    df["macd"] = ema12 - ema26
    df["macd_signal"] = df["macd"].ewm(span=9, adjust=False).mean()
    df["macd_hist"] = df["macd"] - df["macd_signal"]

    tr = pd.concat([
        df["high"] - df["low"],
        (df["high"] - df["close"].shift()).abs(),
        (df["low"] - df["close"].shift()).abs()
    ], axis=1).max(axis=1)
    df["atr"] = tr.ewm(alpha=1/14, adjust=False).mean()

    df["vol_sma20"] = df["volume"].rolling(20).mean()
    df = add_sqzmom_lb(df)
    return df

def evaluate_signal(
    symbol: str, df: pd.DataFrame, currency: str, market: str,
    news_score: float, headline: str, usdt_inr: float | None = None,
    require_volume: bool = True
):
    if df is None or len(df) < 210:
        return

    if is_on_cooldown(symbol):
        logging.info(f"Skipping {symbol}: on {COOLDOWN_HOURS}h cooldown.")
        return

    df = compute_indicators(df)
    last = df.iloc[-2]
    prev = df.iloc[-3]

    if pd.isna(last["atr"]) or pd.isna(last["sqz_val"]):
        return

    has_vol = not pd.isna(last["vol_sma20"]) and last["vol_sma20"] > 0
    if has_vol:
        vol_ratio = float(last["volume"] / last["vol_sma20"])
        vol_spike = vol_ratio >= VOLUME_MULTIPLIER
    else:
        if require_volume:
            return
        vol_ratio = 0.0
        vol_spike = True

    body = abs(last["close"] - last["open"])
    strong_candle = body >= (ATR_BODY_MULTIPLIER * last["atr"])

    recent_sqz_on = bool(df["sqz_on"].iloc[-5:-2].any())
    squeeze_released = recent_sqz_on and bool(last["sqz_off"])

    if REQUIRE_SQUEEZE_RELEASE and not squeeze_released:
        return

    sqz_bullish = last["sqz_val"] > 0 and last["sqz_val"] > prev["sqz_val"]
    sqz_bearish = last["sqz_val"] < 0 and last["sqz_val"] < prev["sqz_val"]

    news_bullish = news_score >= MIN_NEWS_SCORE
    news_bearish = news_score <= -MIN_NEWS_SCORE

    mega_vol = (vol_ratio >= MEGA_VOLUME_MULTIPLIER) if has_vol else True
    mega_breakout = mega_vol and (body >= MEGA_ATR_BODY_MULTIPLIER * last["atr"])

    bullish = (
        last["close"] > last["open"]
        and last["close"] > last["ema50"] > last["ema200"]
        and last["macd"] > last["macd_signal"]
        and last["macd_hist"] > prev["macd_hist"]
        and 60 <= last["rsi"] <= 80
        and vol_spike
        and strong_candle
        and sqz_bullish
        and (news_bullish or mega_breakout)
    )

    bearish = (
        last["close"] < last["open"]
        and last["close"] < last["ema50"] < last["ema200"]
        and last["macd"] < last["macd_signal"]
        and last["macd_hist"] < prev["macd_hist"]
        and 20 <= last["rsi"] <= 40
        and vol_spike
        and strong_candle
        and sqz_bearish
        and (news_bearish or mega_breakout)
    )

    price = float(last["close"])
    atr = float(last["atr"])
    sqz_status = "SQUEEZE RELEASE" if squeeze_released else ("Squeeze ON" if last["sqz_on"] else "Squeeze OFF")
    vol_text = f"{vol_ratio:.1f}x avg" if has_vol else "N/A (Index)"

    if bullish:
        sl = price - (1.5 * atr)
        tp = price + (3.0 * atr)
        title_prefix = "MEGA BULLISH (NEWS BYPASS)" if (mega_breakout and not news_bullish) else "HUGE BULLISH"
        msg = (
            f"Market: {market}\n"
            f"Price: {fmt_price(price, currency, usdt_inr)}\n"
            f"RSI: {last['rsi']:.1f} | Vol: {vol_text}\n"
            f"SQZMOM: {last['sqz_val']:+.4f} ({sqz_status})\n"
            f"FinBERT News: {news_score:+.2f}\n"
            f"Headline: {headline[:100]}\n"
            f"SL: {fmt_price(sl, currency, usdt_inr)}\n"
            f"Target: {fmt_price(tp, currency, usdt_inr)}"
        )
        if send_ntfy(f"{title_prefix}: {symbol}", msg, priority="high", tags="rocket,green_circle"):
            record_alert(symbol, "BULLISH")
            log_trade_journal(
                market, symbol, "BULLISH", currency,
                price, sl, tp,
                float(last["rsi"]), vol_ratio, float(last["sqz_val"]),
                sqz_status, news_score, headline, usdt_inr
            )

    elif bearish:
        sl = price + (1.5 * atr)
        tp = price - (3.0 * atr)
        title_prefix = "MEGA BEARISH (NEWS BYPASS)" if (mega_breakout and not news_bearish) else "HUGE BEARISH"
        msg = (
            f"Market: {market}\n"
            f"Price: {fmt_price(price, currency, usdt_inr)}\n"
            f"RSI: {last['rsi']:.1f} | Vol: {vol_text}\n"
            f"SQZMOM: {last['sqz_val']:+.4f} ({sqz_status})\n"
            f"FinBERT News: {news_score:+.2f}\n"
            f"Headline: {headline[:100]}\n"
            f"SL: {fmt_price(sl, currency, usdt_inr)}\n"
            f"Target: {fmt_price(tp, currency, usdt_inr)}"
        )
        if send_ntfy(f"{title_prefix}: {symbol}", msg, priority="high", tags="warning,red_circle"):
            record_alert(symbol, "BEARISH")
            log_trade_journal(
                market, symbol, "BEARISH", currency,
                price, sl, tp,
                float(last["rsi"]), vol_ratio, float(last["sqz_val"]),
                sqz_status, news_score, headline, usdt_inr
            )

# ---------------- MARKET HOURS HELPERS ----------------
def is_nse_market_open() -> bool:
    now = datetime.now(IST)
    if now.weekday() >= 5:
        return False
    market_open = now.replace(hour=9, minute=15, second=0, microsecond=0)
    market_close = now.replace(hour=15, minute=35, second=0, microsecond=0)
    return market_open <= now <= market_close

def is_us_market_open() -> bool:
    now = datetime.now(US_EASTERN)
    if now.weekday() >= 5:
        return False
    market_open = now.replace(hour=9, minute=30, second=0, microsecond=0)
    market_close = now.replace(hour=16, minute=5, second=0, microsecond=0)
    return market_open <= now <= market_close

def is_weekday() -> bool:
    return datetime.now(IST).weekday() < 5

# ---------------- BINANCE CRYPTO SCANNER ----------------
def get_top_binance_pairs(limit: int = 30) -> list[str]:
    url = "https://data-api.binance.vision/api/v3/ticker/24hr"
    resp = SESSION.get(url, timeout=15)
    resp.raise_for_status()
    tickers = resp.json()

    usdt_pairs = [
        t for t in tickers
        if t["symbol"].endswith("USDT") and t["symbol"] not in STABLECOINS
    ]
    usdt_pairs.sort(key=lambda x: float(x["quoteVolume"]), reverse=True)
    return [t["symbol"] for t in usdt_pairs[:limit]]

def fetch_binance_klines(symbol: str, interval: str = "15m", limit: int = 250) -> pd.DataFrame | None:
    url = "https://data-api.binance.vision/api/v3/klines"
    params = {"symbol": symbol, "interval": interval, "limit": limit}
    try:
        resp = SESSION.get(url, params=params, timeout=10)
        resp.raise_for_status()
        data = resp.json()
        df = pd.DataFrame(data, columns=[
            "open_time", "open", "high", "low", "close", "volume",
            "close_time", "qav", "trades", "tbbav", "tbqav", "ignore"
        ])
        for col in ["open", "high", "low", "close", "volume"]:
            df[col] = df[col].astype(float)
        return df
    except Exception as e:
        logging.warning(f"Binance fetch failed for {symbol}: {e}")
        return None

def scan_crypto():
    logging.info("Scanning top Binance USDT pairs...")
    usdt_inr = get_usdt_inr_rate()
    news_score, headline = get_market_news_sentiment("CRYPTO")

    if abs(news_score) < MIN_NEWS_SCORE:
        logging.info(f"Crypto news neutral ({news_score:+.3f}). Scanning for mega breakouts only...")

    try:
        pairs = get_top_binance_pairs(TOP_CRYPTO_COUNT)
    except Exception as e:
        logging.error(f"Could not fetch Binance top pairs: {e}")
        return

    for symbol in pairs:
        df = fetch_binance_klines(symbol, CRYPTO_INTERVAL)
        evaluate_signal(
            symbol, df, currency="$", market=f"Binance ({CRYPTO_INTERVAL})",
            news_score=news_score, headline=headline, usdt_inr=usdt_inr
        )
        time.sleep(0.15)

# ---------------- YFINANCE BATCH HELPER ----------------
def scan_yfinance_group(
    tickers: list[str], label_map: dict[str, str], currency_map: dict[str, str],
    market_label: str, news_category: str, require_volume: bool = True
):
    news_score, headline = get_market_news_sentiment(news_category)
    if abs(news_score) < MIN_NEWS_SCORE:
        logging.info(f"{news_category} news neutral ({news_score:+.3f}). Scanning {market_label} for mega breakouts only...")

    raw = yf.download(
        tickers=tickers,
        period="30d",
        interval=MARKET_INTERVAL,
        group_by="ticker",
        progress=False,
        threads=True
    )

    for ticker in tickers:
        try:
            df = raw[ticker].dropna().copy() if len(tickers) > 1 else raw.dropna().copy()
            df.columns = [c.lower() for c in df.columns]
            name = label_map.get(ticker, ticker.replace(".NS", ""))
            currency = currency_map.get(ticker, "$")
            evaluate_signal(
                name, df, currency=currency, market=f"{market_label} ({MARKET_INTERVAL})",
                news_score=news_score, headline=headline, require_volume=require_volume
            )
        except Exception as e:
            logging.warning(f"{market_label} scan failed for {ticker}: {e}")

# ---------------- NSE, US & GLOBAL SCANNERS ----------------
def scan_nse_stocks():
    if not FORCE_SCAN_ALL and not is_nse_market_open():
        logging.info("NSE market is closed. Skipping Nifty 50 scan.")
        return
    logging.info("Scanning Nifty 50 NSE stocks...")
    currency_map = {t: "₹" for t in NIFTY_50}
    scan_yfinance_group(NIFTY_50, {}, currency_map, "NSE", "INDIA_NSE", require_volume=True)

def scan_us_stocks():
    if not FORCE_SCAN_ALL and not is_us_market_open():
        logging.info("US market is closed. Skipping US Top 20 scan.")
        return
    logging.info("Scanning US Top 20 stocks...")
    currency_map = {t: "$" for t in US_TOP_STOCKS}
    scan_yfinance_group(US_TOP_STOCKS, {}, currency_map, "US Stocks", "US_MARKETS", require_volume=True)

def scan_global_indices():
    if not FORCE_SCAN_ALL and not is_weekday():
        logging.info("Weekend: global indices & commodities closed. Skipping.")
        return
    logging.info("Scanning Global Indices & Commodities...")
    tickers = list(GLOBAL_INDICES.keys())
    currency_map = {
        "^GSPC": "", "^IXIC": "", "^DJI": "",
        "^NSEI": "", "^BSESN": "",
        "GC=F": "$", "SI=F": "$", "CL=F": "$"
    }
    scan_yfinance_group(
        tickers, GLOBAL_INDICES, currency_map,
        "Global Indices", "GLOBAL_INDICES", require_volume=False
    )

# ---------------- RUNNER & CLI ----------------
def run_scan_cycle():
    init_db()
    for name, fn in [
        ("Crypto", scan_crypto),
        ("NSE", scan_nse_stocks),
        ("US Stocks", scan_us_stocks),
        ("Global Indices", scan_global_indices),
    ]:
        try:
            fn()
        except Exception as e:
            logging.error(f"{name} scan error (will retry next cycle): {e}")
    logging.info("Scan cycle complete.")

def send_test_alert():
    if NTFY_TOPIC == "your_secret_ntfy_topic_here":
        logging.warning("NTFY_TOPIC is still the default placeholder! Set $env:NTFY_TOPIC first.")

    usdt_inr = get_usdt_inr_rate()
    msg = (
        f"Market: Binance (15m) [TEST]\n"
        f"Price: {fmt_price(95000.0, '$', usdt_inr)}\n"
        f"RSI: 68.4 | Vol: 3.1x avg\n"
        f"SQZMOM: +142.5000 (SQUEEZE RELEASE)\n"
        f"FinBERT News: +0.62\n"
        f"Headline: Sample test alert — your ntfy connection is working!\n"
        f"SL: {fmt_price(93500.0, '$', usdt_inr)}\n"
        f"Target: {fmt_price(98000.0, '$', usdt_inr)}"
    )
    if send_ntfy("TEST ALERT: BTCUSDT", msg, priority="high", tags="white_check_mark,rocket"):
        logging.info("Test alert delivered! Check your ntfy app.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Global Market & News Alert Bot")
    parser.add_argument("--test", action="store_true", help="Send a sample ntfy alert and exit")
    parser.add_argument("--once", action="store_true", help="Run a single scan cycle and exit (for GitHub Actions)")
    args = parser.parse_args()

    if args.test:
        send_test_alert()
    elif args.once:
        run_scan_cycle()
    else:
        logging.info(f"Starting continuous 24/7 alert bot (every {SCAN_INTERVAL_MINUTES} mins). Press Ctrl+C to stop.")
        prevent_windows_sleep(True)
        try:
            while True:
                run_scan_cycle()
                logging.info(f"Sleeping {SCAN_INTERVAL_MINUTES} minutes until next scan...")
                time.sleep(SCAN_INTERVAL_MINUTES * 60)
        except KeyboardInterrupt:
            logging.info("Bot stopped by user.")
        finally:
            prevent_windows_sleep(False)
