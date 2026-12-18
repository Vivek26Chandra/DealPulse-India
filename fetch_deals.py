#!/usr/bin/env python3
"""
DealPulse India — Daily Startup Funding Fetcher (Path A)
--------------------------------------------------------
Fetches recent Indian startup funding articles from YourStory, Inc42, and Entrackr
via public RSS feeds (plus 90-day Google News RSS backfill), uses the Gemini API
to extract structured Seed -> Series C rounds, deduplicates overlapping coverage
across publishers, prunes deals older than 90 days, and writes `deals.json`.

Required environment variable:
  GEMINI_API_KEY   Your free API key from Google AI Studio (https://aistudio.google.com)

Optional environment variable:
  GEMINI_MODEL     Override default model (defaults to gemini-4-hydrogen with fallback)
"""

import calendar
import html
import json
import os
import re
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import feedparser
import requests

# ==============================================================================
# 1. CONFIGURATION
# ==============================================================================
OUTPUT_FILE = Path("deals.json")
MAX_AGE_DAYS = 90
USD_TO_INR_CR = 8.4  # Matches frontend USD <-> INR Cr conversion
BATCH_SIZE = 30      # Larger batches -> only 2-3 fast Gemini API calls total
MAX_CANDIDATES = 90  # Cap per run so first backfill completes in < 45 seconds
REQUEST_TIMEOUT = 12 # Fail fast if a publisher RSS feed blocks or stalls

ALLOWED_STAGES = {"Seed", "Pre-Series A", "Series A", "Series B", "Series C"}

# Fastest high-volume free-tier model first; override via GEMINI_MODEL if desired
DEFAULT_MODELS = [
    "gemini-3.5-flash-lite",
    "gemini-3.8-flash",
    "gemini-4-hydrogen",
]

USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36 DealPulseIndia/1.0"
)

# Public publisher RSS feeds + 90-day Google News RSS site backfill
FEED_SOURCES: List[Dict[str, Any]] = [
    # Direct publisher RSS feeds (fast, direct article links)
    {"source": "Inc42", "url": "https://inc42.com/feed/", "is_backfill": False},
    {"source": "Inc42", "url": "https://inc42.com/buzz/feed/", "is_backfill": False},
    {"source": "YourStory", "url": "https://yourstory.com/feed", "is_backfill": False},
    {"source": "Entrackr", "url": "https://entrackr.com/rss", "is_backfill": False},
    # Google News RSS 90-day backfill (populates the last 90 days immediately on Day 1)
    {
        "source": "Inc42",
        "url": "https://news.google.com/rss/search?q=site:inc42.com+(raises+OR+bags+OR+secures+OR+nets+OR+funding)+when:90d&hl=en-IN&gl=IN&ceid=IN:en",
        "is_backfill": True,
    },
    {
        "source": "YourStory",
        "url": "https://news.google.com/rss/search?q=site:yourstory.com+(raises+OR+bags+OR+secures+OR+nets+OR+funding)+when:90d&hl=en-IN&gl=IN&ceid=IN:en",
        "is_backfill": True,
    },
    {
        "source": "Entrackr",
        "url": "https://news.google.com/rss/search?q=site:entrackr.com+(raises+OR+bags+OR+secures+OR+nets+OR+funding)+when:90d&hl=en-IN&gl=IN&ceid=IN:en",
        "is_backfill": True,
    },
]

# Pre-filter regexes to keep only candidate single-startup funding articles
FUNDING_INCLUDE_RE = re.compile(
    r"\b("
    r"raises|raised|raising|bags|bagged|nets|netted|secures|secured|snags|snagged|"
    r"mops up|scoops up|closes|closed|lands|landed|clinch(?:es|ed)|"
    r"seed round|pre-series\s*a|series\s*[abc]|funding round|fresh capital|seed funding"
    r")\b",
    re.IGNORECASE,
)

FUNDING_EXCLUDE_RE = re.compile(
    r"\b("
    r"weekly funding|funding galore|funding roundup|funding report|funding tracker|"
    r"funding winter|top funded|funding alert|this week in funding|"
    r"acquires|acquired|acquisition|files drhp|ipo\b|layoffs|lays off|shuts down"
    r")\b",
    re.IGNORECASE,
)


# ==============================================================================
# 2. TEXT, DATE & DEDUPLICATION HELPERS
# ==============================================================================
def clean_html(raw: str) -> str:
    """Strip HTML tags and collapse whitespace."""
    if not raw:
        return ""
    text = re.sub(r"<[^>]+>", " ", raw)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def normalize_company_key(name: str) -> str:
    """Create a normalized deduplication key from a startup name."""
    s = (name or "").lower().strip()
    s = re.sub(r"\b(pvt\.?|private|limited|ltd\.?|inc\.?|llc|india)\b", "", s)
    s = re.sub(r"[^a-z0-9]+", "", s)
    return s


def slugify(name: str) -> str:
    """Create a URL/DOM-safe stable ID from a startup name."""
    s = (name or "startup").lower().strip()
    s = re.sub(r"[^a-z0-9]+", "-", s).strip("-")
    return s or "startup"


def parse_entry_date(entry: Any) -> Optional[datetime]:
    """Parse an RSS entry's published/updated timestamp into a UTC datetime."""
    for attr in ("published_parsed", "updated_parsed"):
        parsed = getattr(entry, attr, None)
        if parsed:
            try:
                ts = calendar.timegm(parsed)
                return datetime.fromtimestamp(ts, tz=timezone.utc)
            except Exception:
                pass
    return None


def iso_date(dt: datetime) -> str:
    """Format a datetime as YYYY-MM-DD."""
    return dt.strftime("%Y-%m-%d")


def is_within_window(date_str: str, cutoff_iso: str) -> bool:
    """Check if YYYY-MM-DD date_str is on or after cutoff_iso."""
    if not date_str or len(date_str) < 10:
        return False
    return date_str[:10] >= cutoff_iso


# ==============================================================================
# 3. RSS FETCHING & PRE-FILTERING
# ==============================================================================
def fetch_candidate_articles(cutoff_dt: datetime) -> List[Dict[str, Any]]:
    """Download all RSS feeds and return deduplicated candidate funding articles."""
    candidates: List[Dict[str, Any]] = []
    seen_urls: set = set()
    seen_titles: set = set()

    headers = {"User-Agent": USER_AGENT, "Accept": "application/rss+xml, application/xml, text/xml"}

    for feed_cfg in FEED_SOURCES:
        source_name = feed_cfg["source"]
        feed_url = feed_cfg["url"]
        print(f"Fetching {source_name} ({'backfill' if feed_cfg['is_backfill'] else 'direct'}): {feed_url}")

        try:
            resp = requests.get(feed_url, headers=headers, timeout=REQUEST_TIMEOUT)
            resp.raise_for_status()
            parsed = feedparser.parse(resp.content)
        except Exception as exc:
            print(f"  [WARN] Could not fetch {feed_url}: {exc}")
            continue

        entries = getattr(parsed, "entries", []) or []
        kept_count = 0

        for entry in entries:
            title = clean_html(getattr(entry, "title", ""))
            # Google News appends " - Inc42" / " - YourStory" at the end of titles
            title_clean = re.sub(r"\s*[-–|]\s*(Inc42|YourStory|Entrackr).*$", "", title, flags=re.IGNORECASE).strip()
            summary = clean_html(getattr(entry, "summary", "") or getattr(entry, "description", ""))
            link = (getattr(entry, "link", "") or "").strip()

            if not title_clean or not link:
                continue

            pub_dt = parse_entry_date(entry) or datetime.now(timezone.utc)
            if pub_dt < cutoff_dt:
                continue

            combined = f"{title_clean} {summary[:350]}"
            if not FUNDING_INCLUDE_RE.search(combined):
                continue
            if FUNDING_EXCLUDE_RE.search(title_clean):
                continue

            norm_title = re.sub(r"[^a-z0-9]+", "", title_clean.lower())
            if link in seen_urls or norm_title in seen_titles:
                continue

            seen_urls.add(link)
            seen_titles.add(norm_title)

            candidates.append({
                "source": source_name,
                "url": link,
                "is_backfill": feed_cfg["is_backfill"],
                "title": title_clean,
                "summary": summary[:450],
                "published_date": iso_date(pub_dt),
            })
            kept_count += 1

        print(f"  -> {len(entries)} entries scanned, {kept_count} candidate funding articles kept.")

    # Sort newest first and cap to keep runs fast and well under free-tier limits
    candidates.sort(key=lambda x: x["published_date"], reverse=True)
    return candidates[:MAX_CANDIDATES]


# ==============================================================================
# 4. GEMINI API STRUCTURED EXTRACTION
# ==============================================================================
def build_extraction_prompt(batch: List[Dict[str, Any]]) -> str:
    """Build a compact, strict JSON extraction prompt for a batch of articles."""
    articles_payload = [
        {
            "index": idx,
            "source": art["source"],
            "date": art["published_date"],
            "title": art["title"],
            "summary": art["summary"],
        }
        for idx, art in enumerate(batch)
    ]

    return f"""You are a precise Indian startup funding data analyst.
Analyze the following news headlines/summaries and extract ONLY single-company equity funding rounds for Indian startups at these exact stages:
- "Seed" (also map Pre-Seed, Angel, Seed extension to "Seed")
- "Pre-Series A" (also map Pre-Series A1/A2 to "Pre-Series A")
- "Series A"
- "Series B"
- "Series C"

STRICT EXCLUSION RULES — skip an article completely if:
- It is NOT a funding announcement (e.g., opinion, earnings, layoffs, hiring, product launch, acquisition, IPO, VC fund launch).
- It is a multi-startup roundup/summary article.
- It is strictly debt-only (venture debt / NCDs without equity) or Series D / E / F / Late-stage / Growth IPO round.
- The startup is clearly NOT an Indian startup.

For each valid Seed to Series C funding announcement, output an object in a JSON array with these exact keys:
- "article_index": integer matching the input "index"
- "name": string (clean startup brand name only, no descriptors)
- "website": string (the startup's official domain if well-known or mentioned, e.g. "razorpay.com" or "zepto.com", without https://, or "" if unsure)
- "city": string (Indian HQ city such as "Bengaluru", "Delhi NCR", "Mumbai", "Hyderabad", "Pune", "Chennai", "Jaipur", "Kolkata", or "India" if not mentioned)
- "stage": one of ["Seed", "Pre-Series A", "Series A", "Series B", "Series C"]
- "amountUsdM": number in USD Millions rounded to 2 decimals. Convert INR Crores using 1 USD Million = {USD_TO_INR_CR} INR Crore (e.g., ₹42 Cr -> 5.0). Use 0 if undisclosed.
- "sector": concise category, strongly preferring one of ["SaaS / AI", "FinTech", "ClimateTech", "HealthTech", "DevTools", "Consumer / D2C", "DeepTech", "Logistics", "EdTech", "AgriTech", "B2B Commerce"]
- "leadInvestors": array of 1 to 4 investor names (or ["Undisclosed"] if none mentioned)
- "useOfFunds": crisp 1-sentence summary (max 180 chars) of what the startup builds and how it plans to use the funding

Return ONLY a valid JSON array (return [] if none qualify).

Articles:
{json.dumps(articles_payload, ensure_ascii=False)}
"""


def call_gemini_extract(api_key: str, batch: List[Dict[str, Any]], models: List[str]) -> List[Dict[str, Any]]:
    """Call Gemini REST API with structured JSON output and automatic model/retry fallback."""
    prompt = build_extraction_prompt(batch)
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {
            "temperature": 0.1,
            "responseMimeType": "application/json",
        },
    }

    last_error = None
    for model in models:
        endpoint = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        for attempt in range(2):
            try:
                t0 = time.time()
                resp = requests.post(
                    endpoint,
                    params={"key": api_key},
                    json=payload,
                    timeout=30,
                )
                if resp.status_code in (400, 401, 403):
                    print(f"  [ERROR] {model} returned HTTP {resp.status_code}: {resp.text[:200]}")
                    return []
                if resp.status_code in (429, 503):
                    wait_sec = 5 * (attempt + 1)
                    print(f"  [WAIT] {model} returned {resp.status_code}; retrying in {wait_sec}s...")
                    time.sleep(wait_sec)
                    continue
                if resp.status_code == 404:
                    print(f"  [INFO] Model {model} unavailable (404), trying next model...")
                    break

                resp.raise_for_status()
                body = resp.json()
                candidates = body.get("candidates") or []
                if not candidates:
                    return []

                parts = candidates[0].get("content", {}).get("parts") or []
                raw_text = "".join(p.get("text", "") for p in parts).strip()
                # Strip accidental markdown code fences if present
                raw_text = re.sub(r"^```(?:json)?\s*", "", raw_text)
                raw_text = re.sub(r"\s*```$", "", raw_text)

                parsed = json.loads(raw_text)
                elapsed = time.time() - t0
                print(f"  -> {model} parsed batch in {elapsed:.1f}s")
                if isinstance(parsed, list):
                    return parsed
                if isinstance(parsed, dict) and isinstance(parsed.get("deals"), list):
                    return parsed["deals"]
                return []
            except Exception as exc:
                last_error = exc
                print(f"  [WARN] Gemini error ({model}, attempt {attempt + 1}): {exc}")
                time.sleep(2)

    print(f"  [ERROR] Batch extraction failed after fallbacks: {last_error}")
    return []


# ==============================================================================
# 5. MERGING, DEDUPLICATION & 90-DAY PRUNING
# ==============================================================================
def load_existing_deals() -> List[Dict[str, Any]]:
    """Load existing deals.json if present so historical 90-day deals are preserved."""
    if not OUTPUT_FILE.exists():
        return []
    try:
        data = json.loads(OUTPUT_FILE.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("deals"), list):
            return data["deals"]
        if isinstance(data, list):
            return data
    except Exception as exc:
        print(f"[WARN] Could not read existing {OUTPUT_FILE}: {exc}")
    return []


def merge_sources(existing: List[Dict[str, str]], incoming: List[Dict[str, str]]) -> List[Dict[str, str]]:
    """Merge publisher source links, preferring direct publisher URLs over Google News redirects."""
    by_name: Dict[str, Dict[str, str]] = {}
    for src in (existing or []) + (incoming or []):
        name = (src.get("name") or "").strip()
        url = (src.get("url") or "").strip()
        if not name or not url:
            continue
        prev = by_name.get(name)
        if not prev:
            by_name[name] = {"name": name, "url": url}
        else:
            prev_is_gnews = "news.google.com" in prev["url"]
            new_is_gnews = "news.google.com" in url
            if prev_is_gnews and not new_is_gnews:
                by_name[name] = {"name": name, "url": url}
    return list(by_name.values())


def merge_and_prune(existing_deals: List[Dict[str, Any]], new_deals: List[Dict[str, Any]], cutoff_iso: str) -> List[Dict[str, Any]]:
    """Deduplicate startups by normalized name and drop deals older than 90 days."""
    merged: Dict[str, Dict[str, Any]] = {}

    for deal in existing_deals + new_deals:
        name = (deal.get("name") or "").strip()
        stage = (deal.get("stage") or "").strip()
        funded_date = (deal.get("fundedDate") or "")[:10]

        if not name or stage not in ALLOWED_STAGES:
            continue
        if not is_within_window(funded_date, cutoff_iso):
            continue

        key = normalize_company_key(name)
        if not key:
            continue

        # Normalize numeric amount safely
        try:
            amt = round(float(deal.get("amountUsdM") or 0), 2)
            if amt < 0 or amt > 500:  # Sanity guard against bad parses
                amt = 0.0
        except (TypeError, ValueError):
            amt = 0.0

        investors = [str(i).strip() for i in (deal.get("leadInvestors") or []) if str(i).strip()]
        if not investors:
            investors = ["Undisclosed"]

        raw_website = (deal.get("website") or "").strip().lower()
        raw_website = re.sub(r"^https?://", "", raw_website)
        raw_website = re.sub(r"^www\.", "", raw_website).split("/")[0].strip()
        if "." not in raw_website or " " in raw_website:
            raw_website = ""

        logo_url = (deal.get("logoUrl") or "").strip()
        if not logo_url and raw_website:
            logo_url = f"https://www.google.com/s2/favicons?domain={raw_website}&sz=128"

        clean_record = {
            "id": deal.get("id") or slugify(name),
            "name": name,
            "website": raw_website,
            "logoUrl": logo_url,
            "city": (deal.get("city") or "India").strip(),
            "stage": stage,
            "amountUsdM": amt,
            "sector": (deal.get("sector") or "SaaS / AI").strip(),
            "leadInvestors": investors[:5],
            "fundedDate": funded_date,
            "useOfFunds": (deal.get("useOfFunds") or "").strip()[:240],
            "sources": merge_sources([], deal.get("sources") or []),
        }

        if key not in merged:
            merged[key] = clean_record
        else:
            cur = merged[key]
            # Merge sources across YourStory, Inc42, and Entrackr
            cur["sources"] = merge_sources(cur["sources"], clean_record["sources"])
            # Preserve website & logo if discovered by either source
            if not cur.get("website") and clean_record["website"]:
                cur["website"] = clean_record["website"]
            if not cur.get("logoUrl") and clean_record["logoUrl"]:
                cur["logoUrl"] = clean_record["logoUrl"]
            # Prefer non-zero funding amount
            if cur["amountUsdM"] <= 0 and clean_record["amountUsdM"] > 0:
                cur["amountUsdM"] = clean_record["amountUsdM"]
            # Prefer specific city over generic "India"
            if cur["city"].lower() == "india" and clean_record["city"].lower() != "india":
                cur["city"] = clean_record["city"]
            # Merge unique investors (drop "Undisclosed" if real investors exist)
            inv_pool = [i for i in cur["leadInvestors"] + clean_record["leadInvestors"] if i.lower() != "undisclosed"]
            dedup_inv: List[str] = []
            seen_inv = set()
            for inv in inv_pool:
                if inv.lower() not in seen_inv:
                    seen_inv.add(inv.lower())
                    dedup_inv.append(inv)
            cur["leadInvestors"] = dedup_inv[:5] if dedup_inv else ["Undisclosed"]
            # Keep richer summary and latest coverage date
            if len(clean_record["useOfFunds"]) > len(cur["useOfFunds"]):
                cur["useOfFunds"] = clean_record["useOfFunds"]
            if clean_record["fundedDate"] > cur["fundedDate"]:
                cur["fundedDate"] = clean_record["fundedDate"]
                cur["stage"] = clean_record["stage"]

    result = list(merged.values())
    result.sort(key=lambda d: (d["fundedDate"], d["amountUsdM"]), reverse=True)
    return result


# ==============================================================================
# 6. MAIN PIPELINE ENTRYPOINT
# ==============================================================================
def main() -> int:
    # Flush print() logs immediately so GitHub Actions streams live progress
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)

    api_key = (os.getenv("GEMINI_API_KEY") or "").strip()
    if not api_key:
        print("[ERROR] GEMINI_API_KEY environment variable is missing.", file=sys.stderr)
        print("        Add it in GitHub -> Settings -> Secrets and variables -> Actions.", file=sys.stderr)
        return 1

    custom_model = (os.getenv("GEMINI_MODEL") or "").strip()
    models = ([custom_model] if custom_model else []) + [m for m in DEFAULT_MODELS if m != custom_model]

    now_utc = datetime.now(timezone.utc)
    cutoff_dt = now_utc - timedelta(days=MAX_AGE_DAYS)
    cutoff_iso = iso_date(cutoff_dt)

    print(f"=== DealPulse India Fetcher | Cutoff: {cutoff_iso} (last {MAX_AGE_DAYS} days) ===")
    existing_deals = load_existing_deals()
    print(f"Loaded {len(existing_deals)} existing deals from {OUTPUT_FILE}.")

    # Collect already-processed article URLs so we do not re-spend API calls on known links
    known_urls = {
        src.get("url", "")
        for deal in existing_deals
        for src in (deal.get("sources") or [])
    }

    candidates = fetch_candidate_articles(cutoff_dt)
    fresh_candidates = [c for c in candidates if c["url"] not in known_urls]
    print(f"Total candidates: {len(candidates)} | New (unseen) candidates to parse: {len(fresh_candidates)}")

    newly_extracted: List[Dict[str, Any]] = []
    for start in range(0, len(fresh_candidates), BATCH_SIZE):
        batch = fresh_candidates[start : start + BATCH_SIZE]
        print(f"Extracting batch {start // BATCH_SIZE + 1} ({len(batch)} articles) via Gemini...")
        extracted_items = call_gemini_extract(api_key, batch, models)

        for item in extracted_items:
            if not isinstance(item, dict):
                continue
            idx = item.get("article_index")
            if not isinstance(idx, int) or idx < 0 or idx >= len(batch):
                continue
            article = batch[idx]
            stage = (item.get("stage") or "").strip()
            if stage not in ALLOWED_STAGES:
                continue

            newly_extracted.append({
                "id": slugify(item.get("name", "")),
                "name": (item.get("name") or "").strip(),
                "website": (item.get("website") or "").strip(),
                "logoUrl": "",
                "city": (item.get("city") or "India").strip(),
                "stage": stage,
                "amountUsdM": item.get("amountUsdM", 0),
                "sector": (item.get("sector") or "SaaS / AI").strip(),
                "leadInvestors": item.get("leadInvestors") or ["Undisclosed"],
                "fundedDate": article["published_date"],
                "useOfFunds": (item.get("useOfFunds") or "").strip(),
                "sources": [{"name": article["source"], "url": article["url"]}],
            })

        # Gentle pause between batches to stay well under free-tier RPM limits
        if start + BATCH_SIZE < len(fresh_candidates):
            time.sleep(2)

    print(f"Extracted {len(newly_extracted)} valid Seed -> Series C funding deals from new articles.")
    final_deals = merge_and_prune(existing_deals, newly_extracted, cutoff_iso)

    output_payload = {
        "updatedAt": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "windowDays": MAX_AGE_DAYS,
        "count": len(final_deals),
        "deals": final_deals,
    }

    OUTPUT_FILE.write_text(
        json.dumps(output_payload, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"Saved {len(final_deals)} deduplicated deals (last {MAX_AGE_DAYS}d) to {OUTPUT_FILE}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
