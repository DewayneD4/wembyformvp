#!/usr/bin/env python3
"""Rebuild the per-minute NBA MVP Race site from current regular-season stats.

Run from the repository root:

    python3 build.py

Writes index.html, app.js, data.js, styles.css, and data/mvp.json next to this
script. If data/history.json is present it is embedded in the page and data.js
but not refetched. Never touches CNAME, README, or data/history.json. Standard library only.
"""

from __future__ import annotations

import argparse
import unicodedata
import re
import concurrent.futures
import json
import math
import shutil
import socket
import statistics
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta
from html import escape
from pathlib import Path
from zoneinfo import ZoneInfo

ROOT = Path(__file__).resolve().parent
# Files are written to the repo root (next to this script). Never touch CNAME / README.
SITE = ROOT
DATA_DIR = SITE / "data"
TZ = ZoneInfo("America/Chicago")

DEFAULT_MIN_GP = 12
MIN_GP = DEFAULT_MIN_GP  # kept as the preferred threshold
MIN_MPG = 20.0
MVP_TABLE_N = 100
NBA_TIMEOUT = 12
ESPN_TIMEOUT = 15
MAX_RETRIES = 3
PROTECTED_NAMES = {"CNAME", "README.md", "README", "LICENSE", ".gitignore", "build.py"}
SITE_OUTPUTS = (
    "index.html",
    "app.js",
    "data.js",
    "styles.css",
    "data/mvp.json",
)

# Even weights: each of the 10 components is ±0.10 (turnovers are negative
# because lower is better). The signed sum is 0.80 because turnovers subtract.
WEIGHTS = {
    "pts_min": 0.10,
    "reb_min": 0.10,
    "ast_min": 0.10,
    "stl_min": 0.10,
    "blk_min": 0.10,
    "fg3m_min": 0.10,
    "tov_min": -0.10,
    "ts": 0.10,
    "plus_min": 0.10,
    "team_wp": 0.10,
}

WEIGHT_LABELS = {
    "pts_min": "Points / min",
    "reb_min": "Rebounds / min",
    "ast_min": "Assists / min",
    "stl_min": "Steals / min",
    "blk_min": "Blocks / min",
    "fg3m_min": "3-pointers / min",
    "tov_min": "Turnovers / min (lower is better)",
    "ts": "True shooting %",
    "plus_min": "Plus-minus / min",
    "team_wp": "Team win %",
}

NBA_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Origin": "https://www.nba.com",
    "Referer": "https://www.nba.com/stats/players/traditional",
    "x-nba-stats-origin": "stats",
    "x-nba-stats-token": "true",
}

ESPN_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json",
}


def now_ct() -> datetime:
    return datetime.now(TZ)


def season_candidates(when: datetime | None = None) -> list[str]:
    when = when or now_ct()
    year, month = when.year, when.month
    if month >= 10:
        start = year
    elif month <= 6:
        start = year - 1
    else:
        # July–September: previous season is complete; next may not have started.
        start = year if month >= 9 else year - 1
    seasons = [f"{start}-{str(start + 1)[2:]}"]
    # Always offer the adjacent season as a fallback probe.
    other_start = start - 1 if month >= 10 or month <= 6 else start - 1
    alt = f"{other_start}-{str(other_start + 1)[2:]}"
    if alt not in seasons:
        seasons.append(alt)
    # Late October safety: also try the upcoming label if we started from prior.
    upcoming = f"{year}-{str(year + 1)[2:]}"
    if upcoming not in seasons:
        seasons.insert(0 if month >= 9 else len(seasons), upcoming)
    # Deduplicate, prefer first
    seen = []
    for s in seasons:
        if s not in seen:
            seen.append(s)
    return seen


def http_get_json(url: str, headers: dict, timeout: int = NBA_TIMEOUT, retries: int = MAX_RETRIES):
    """GET JSON with a short timeout and a few retries. Fail fast so ESPN can take over."""
    last = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read()
            return json.loads(raw), raw
        except urllib.error.HTTPError as exc:
            last = RuntimeError(f"HTTP {exc.code} for {url}")
            # 4xx other than 429 is unlikely to recover, but a single retry is cheap.
            wait = 0.6 * (attempt + 1)
            if exc.code in (403, 429, 500, 502, 503, 504):
                wait = 1.0 * (attempt + 1)
            elif exc.code in (400, 401, 404) and attempt >= 1:
                break
            if attempt < retries - 1:
                time.sleep(wait)
        except (urllib.error.URLError, TimeoutError, socket.timeout, json.JSONDecodeError, OSError) as exc:
            last = exc
            if attempt < retries - 1:
                time.sleep(0.8 * (attempt + 1))
    raise RuntimeError(f"GET failed after {retries} tries ({timeout}s timeout): {url} ({last})")


# --- plus-minus from box scores (used when the stats API omits it) ---

PLUSMINUS_CACHE = ROOT / "data" / "plusminus_cache.json"
BOX_TIMEOUT = 12
BOX_WORKERS = 8
NAME_SUFFIXES = frozenset({"jr", "sr", "ii", "iii", "iv", "v"})

CDN_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Origin": "https://www.nba.com",
    "Referer": "https://www.nba.com/game",
}


def fold_name(name: str) -> str:
    """Lowercase ASCII letters/digits only, accents stripped, suffixes dropped."""
    s = unicodedata.normalize("NFKD", name or "")
    s = "".join(c for c in s if not unicodedata.combining(c))
    s = s.lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    parts = [p for p in s.split() if p and p not in NAME_SUFFIXES]
    return " ".join(parts)


def _name_key_candidates(name: str, team: str = "") -> list[str]:
    folded = fold_name(name)
    if not folded:
        return []
    parts = folded.split()
    team_k = (team or "").strip().lower()
    keys = [folded]
    if team_k:
        keys.append(folded + "|" + team_k)
    if len(parts) >= 2:
        last_first = parts[-1] + " " + parts[0]
        initial_last = parts[0][0] + " " + parts[-1]
        keys.extend([last_first, initial_last])
        if team_k:
            keys.extend(
                [
                    last_first + "|" + team_k,
                    initial_last + "|" + team_k,
                    parts[-1] + "|" + team_k,
                ]
            )
    # unique, stable order
    out, seen = [], set()
    for k in keys:
        if k not in seen:
            seen.add(k)
            out.append(k)
    return out


def _as_int_id(value):
    try:
        return int(value)
    except (TypeError, ValueError):
        return None


def load_pm_cache(path: Path) -> dict:
    if not path.exists():
        return {"season": "", "source": "", "games": {}}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {"season": "", "source": "", "games": {}}
    if not isinstance(data, dict) or not isinstance(data.get("games"), dict):
        return {"season": "", "source": "", "games": {}}
    data.setdefault("season", "")
    data.setdefault("source", "")
    return data


def save_pm_cache(path: Path, cache: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(
        json.dumps(cache, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    tmp.replace(path)


def _season_yy(season: str) -> str:
    parts = (season or "").split("-")
    if len(parts) >= 2 and parts[1]:
        return parts[1][-2:]
    if parts and parts[0]:
        return str(int(parts[0]) + 1)[-2:]
    return ""


def _parse_iso_date(raw: str) -> str:
    text = (raw or "").strip()
    if len(text) >= 10 and text[4] == "-" and text[7] == "-":
        return text[:10]
    return ""


def fetch_nba_cdn_schedule(season: str) -> dict:
    yy = _season_yy(season)
    urls = []
    if yy:
        urls.append(f"https://cdn.nba.com/static/json/staticData/scheduleLeagueV2_{yy}.json")
    urls.append("https://cdn.nba.com/static/json/staticData/scheduleLeagueV2.json")
    last = None
    for url in urls:
        try:
            data, _raw = http_get_json(url, CDN_HEADERS, timeout=20)
            return data
        except Exception as exc:
            last = exc
    raise RuntimeError(f"NBA CDN schedule failed: {last}")


def list_completed_rs_games(schedule: dict, as_of_iso: str) -> list[dict]:
    league = schedule.get("leagueSchedule") or schedule
    games = []
    seen = set()
    for day in league.get("gameDates") or []:
        day_date = _parse_iso_date(day.get("gameDate") or "")
        for g in day.get("games") or []:
            gid = str(g.get("gameId") or "")
            if not gid.startswith("002") or gid in seen:
                continue
            if int(g.get("gameStatus") or 0) != 3:
                continue
            raw = (
                g.get("gameDateEst")
                or g.get("gameDateTimeEst")
                or g.get("gameDateUTC")
                or day_date
            )
            date_iso = _parse_iso_date(str(raw)) or day_date
            if as_of_iso and date_iso and date_iso > as_of_iso:
                continue
            seen.add(gid)
            games.append({"id": gid, "date": date_iso})
    return games


def extract_nba_box_players(payload: dict) -> list[dict]:
    out = []
    game = payload.get("game") or {}
    for side in ("homeTeam", "awayTeam"):
        team = game.get(side) or {}
        tri = team.get("teamTricode") or ""
        for p in team.get("players") or []:
            st = p.get("statistics") or {}
            mins = st.get("minutes") or ""
            pm = st.get("plusMinusPoints")
            played = p.get("played")
            if played is False and not pm:
                continue
            empty_min = (not mins) or mins in (
                "PT00M00.00S",
                "PT00M00S",
                "0:00",
                "00:00",
            )
            if empty_min and not pm:
                continue
            name = p.get("name") or f"{p.get('firstName', '')} {p.get('familyName', '')}".strip()
            out.append(
                {
                    "id": _as_int_id(p.get("personId")),
                    "name": name,
                    "team": tri,
                    "pm": float(pm or 0),
                }
            )
    return out


def extract_espn_box_players(payload: dict) -> list[dict]:
    out = []
    box = payload.get("boxscore") or {}
    for team in box.get("players") or []:
        team_info = team.get("team") or {}
        tri = team_info.get("abbreviation") or ""
        for stat_group in team.get("statistics") or []:
            names = [str(n).strip() for n in (stat_group.get("names") or [])]
            keys = [str(n).strip() for n in (stat_group.get("keys") or [])]
            labels = [str(n).strip() for n in (stat_group.get("labels") or [])]
            pm_idx = None
            for idx, label in enumerate(names or keys or labels):
                if label.replace(" ", "").lower() in {"+/-", "plusminus", "plus-minus"}:
                    pm_idx = idx
                    break
            if pm_idx is None:
                continue
            for ath in stat_group.get("athletes") or []:
                athlete = ath.get("athlete") or ath
                name = (
                    athlete.get("displayName")
                    or athlete.get("shortName")
                    or ""
                )
                stats = ath.get("stats") or []
                if pm_idx >= len(stats):
                    continue
                raw_pm = stats[pm_idx]
                try:
                    pm = float(str(raw_pm).replace("+", "") or 0)
                except ValueError:
                    continue
                # skip DNP / empty lines
                if not name:
                    continue
                did_not = (ath.get("didNotPlay") is True) or (str(ath.get("reason") or "").lower() in {"dnp", "did not play"})
                if did_not and pm == 0:
                    continue
                team_abbr = tri
                if not team_abbr:
                    team_abbr = (athlete.get("team") or {}).get("abbreviation") or ""
                out.append(
                    {
                        "id": _as_int_id(athlete.get("id")),
                        "name": name,
                        "team": team_abbr,
                        "pm": pm,
                    }
                )
    return out


def _sum_pm_from_games(games: dict) -> tuple[dict, dict]:
    """Return (by_nba_id, unique_name_keys) totals from a games map."""
    by_id: dict[int, dict] = {}
    recs: list[dict] = []
    for _gid, game in games.items():
        for row in game.get("players") or []:
            name = row.get("name") or ""
            team = row.get("team") or ""
            pm = float(row.get("pm") or 0)
            pid = _as_int_id(row.get("id"))
            if pid is not None:
                slot = by_id.get(pid)
                if slot is None:
                    slot = {"id": pid, "name": name, "team": team, "pm": 0.0}
                    by_id[pid] = slot
                    recs.append(slot)
                slot["pm"] += pm
                if name:
                    slot["name"] = name
                if team:
                    slot["team"] = team
            else:
                recs.append({"id": None, "name": name, "team": team, "pm": pm})
    # Collapse nameless-id-less rows into name+team buckets first
    # Recs with ids already accumulated. Recs without ids need merging by name.
    nameless = [r for r in recs if r.get("id") is None]
    named_no_id: dict[str, dict] = {}
    for r in nameless:
        key = fold_name(r["name"]) + "|" + (r.get("team") or "").lower()
        if not fold_name(r["name"]):
            continue
        slot = named_no_id.get(key)
        if slot is None:
            named_no_id[key] = {"id": None, "name": r["name"], "team": r.get("team") or "", "pm": r["pm"]}
        else:
            slot["pm"] += r["pm"]
    all_recs = list(by_id.values()) + list(named_no_id.values())

    key_map: dict[str, object] = {}
    for rec in all_recs:
        for key in _name_key_candidates(rec["name"], rec.get("team") or ""):
            if key in key_map and key_map[key] is not rec:
                key_map[key] = None  # ambiguous
            else:
                key_map[key] = rec
    unique = {k: v for k, v in key_map.items() if v is not None}
    return by_id, unique


def _fetch_nba_box_game(gid: str) -> tuple[str, list[dict]]:
    url = f"https://cdn.nba.com/static/json/liveData/boxscore/boxscore_{gid}.json"
    data, _raw = http_get_json(url, CDN_HEADERS, timeout=BOX_TIMEOUT)
    return gid, extract_nba_box_players(data)


def _espn_scoreboard_events(date_iso: str) -> list[dict]:
    ymd = date_iso.replace("-", "")
    url = (
        "https://site.api.espn.com/apis/site/v2/sports/basketball/nba/"
        f"scoreboard?dates={ymd}"
    )
    data, _raw = http_get_json(url, ESPN_HEADERS, timeout=ESPN_TIMEOUT)
    events = []
    for ev in data.get("events") or []:
        eid = str(ev.get("id") or "")
        if not eid:
            continue
        status = ((ev.get("status") or {}).get("type") or {})
        completed = bool(status.get("completed")) or str(status.get("name") or "").upper() == "STATUS_FINAL"
        if not completed:
            continue
        # Skip all-star / preseason when the season type is present.
        season_slug = str(((ev.get("season") or {}).get("slug") or ev.get("seasonType") or "")).lower()
        if "preseason" in season_slug or "allstar" in season_slug or "all-star" in season_slug:
            continue
        events.append({"id": eid, "date": date_iso})
    return events


def _fetch_espn_box_game(eid: str) -> tuple[str, list[dict]]:
    url = (
        "https://site.api.espn.com/apis/site/v2/sports/basketball/nba/"
        f"summary?event={eid}"
    )
    data, _raw = http_get_json(url, ESPN_HEADERS, timeout=ESPN_TIMEOUT)
    return f"espn:{eid}", extract_espn_box_players(data)


def _fetch_missing_games(
    missing: list[dict],
    fetcher,
    cache: dict,
    backend: str,
) -> tuple[int, int]:
    """Fetch missing games concurrently, write into cache['games']. Returns (ok, fail)."""
    if not missing:
        return 0, 0
    ok = fail = 0
    total = len(missing)
    print(f"  Fetching {total} {backend} box scores ({BOX_WORKERS} workers) …", flush=True)
    done = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=BOX_WORKERS) as pool:
        futs = {pool.submit(fetcher, g["id"]): g for g in missing}
        for fut in concurrent.futures.as_completed(futs):
            game = futs[fut]
            done += 1
            try:
                key, rows = fut.result()
                cache.setdefault("games", {})[key] = {
                    "date": game.get("date") or "",
                    "players": rows,
                }
                ok += 1
            except Exception as exc:
                fail += 1
                if fail <= 5:
                    print(f"    box score {game['id']} failed: {exc}", flush=True)
            if done % 50 == 0 or done == total:
                print(f"    {done}/{total} box scores ({ok} ok, {fail} failed)", flush=True)
            if ok and ok % 25 == 0:
                cache["source"] = backend
                save_pm_cache(PLUSMINUS_CACHE, cache)
    cache["source"] = backend
    save_pm_cache(PLUSMINUS_CACHE, cache)
    return ok, fail


def ingest_nba_cdn_plus_minus(season: str, as_of_iso: str, cache: dict) -> dict:
    schedule = fetch_nba_cdn_schedule(season)
    wanted = list_completed_rs_games(schedule, as_of_iso)
    if not wanted:
        raise RuntimeError("NBA CDN schedule listed no completed regular-season games")
    have = set(cache.get("games") or {})
    missing = [g for g in wanted if g["id"] not in have]
    ok, fail = _fetch_missing_games(missing, _fetch_nba_box_game, cache, "nba_cdn")
    cache["season"] = season
    cache["source"] = "nba_cdn"
    save_pm_cache(PLUSMINUS_CACHE, cache)
    # Only regular-season NBA game IDs through as_of
    wanted_ids = {g["id"] for g in wanted}
    games = {gid: rec for gid, rec in (cache.get("games") or {}).items() if gid in wanted_ids}
    if len(games) < max(1, int(0.8 * len(wanted))):
        raise RuntimeError(
            f"NBA CDN box scores incomplete ({len(games)}/{len(wanted)} games, {fail} failed)"
        )
    return {
        "source": "nba_cdn",
        "label": "cdn.nba.com liveData box scores",
        "games_wanted": len(wanted),
        "games_used": len(games),
        "fetched": ok,
        "failed": fail,
        "games": games,
    }


def ingest_espn_plus_minus(season: str, as_of_iso: str, cache: dict) -> dict:
    if not as_of_iso:
        as_of_iso = now_ct().date().isoformat()
    start_year = int(season.split("-")[0])
    start = datetime(start_year, 10, 1).date()
    end = datetime.fromisoformat(as_of_iso).date()
    dates = []
    cur = start
    while cur <= end:
        dates.append(cur.isoformat())
        cur += timedelta(days=1)
    print(f"  Scanning ESPN scoreboards for {len(dates)} dates ({start}–{end}) …", flush=True)
    events = []
    seen = set()
    for i, d in enumerate(dates, 1):
        try:
            for ev in _espn_scoreboard_events(d):
                if ev["id"] not in seen:
                    seen.add(ev["id"])
                    events.append(ev)
        except Exception as exc:
            if i <= 3:
                print(f"    scoreboard {d} failed: {exc}", flush=True)
        if i % 15 == 0 or i == len(dates):
            print(f"    scoredates {i}/{len(dates)}, events={len(events)}", flush=True)
    if not events:
        raise RuntimeError("ESPN scoreboard listed no completed games")
    have = set(cache.get("games") or {})
    missing = [e for e in events if f"espn:{e['id']}" not in have]
    ok, fail = _fetch_missing_games(missing, _fetch_espn_box_game, cache, "espn_box")
    cache["season"] = season
    cache["source"] = "espn_box"
    save_pm_cache(PLUSMINUS_CACHE, cache)
    wanted_ids = {f"espn:{e['id']}" for e in events}
    games = {gid: rec for gid, rec in (cache.get("games") or {}).items() if gid in wanted_ids}
    if len(games) < max(1, int(0.8 * len(events))):
        raise RuntimeError(
            f"ESPN box scores incomplete ({len(games)}/{len(events)} games, {fail} failed)"
        )
    return {
        "source": "espn_box",
        "label": "ESPN game summaries (box-score plus-minus)",
        "games_wanted": len(events),
        "games_used": len(games),
        "fetched": ok,
        "failed": fail,
        "games": games,
    }


def attach_boxscore_plus_minus(
    players: list[dict],
    games: dict,
    allow_nba_ids: bool,
) -> dict:
    by_id, unique_keys = _sum_pm_from_games(games)
    matched_id = matched_name = unmatched = 0
    unmatched_names = []
    for p in players:
        rec = None
        how = None
        if allow_nba_ids:
            pid = _as_int_id(p.get("id"))
            if pid is not None and pid in by_id:
                rec = by_id[pid]
                how = "id"
        if rec is None:
            for key in _name_key_candidates(p.get("name") or "", p.get("team") or ""):
                if key in unique_keys:
                    rec = unique_keys[key]
                    how = "name"
                    break
        if rec is not None:
            p["plus_minus"] = float(rec["pm"])
            p["has_plus_minus"] = True
            if how == "id":
                matched_id += 1
            else:
                matched_name += 1
        else:
            p["plus_minus"] = 0.0
            p["has_plus_minus"] = True
            unmatched += 1
            if (p.get("min") or 0) >= 100:
                unmatched_names.append(f"{p.get('name')} ({p.get('team')})")
    if unmatched_names:
        preview = ", ".join(unmatched_names[:8])
        more = f" +{len(unmatched_names) - 8} more" if len(unmatched_names) > 8 else ""
        print(f"  Unmatched players with 100+ minutes: {preview}{more}", flush=True)
    return {
        "matched_id": matched_id,
        "matched_name": matched_name,
        "unmatched": unmatched,
    }


def ensure_plus_minus(players: list[dict], src: dict, as_of_iso: str) -> dict:
    """Attach season plus-minus when the primary stats payload omitted it."""
    with_pm = [p for p in players if p.get("has_plus_minus")]
    # Stats API already provided plus-minus for everyone (typical NBA.com path).
    if with_pm and all(p.get("has_plus_minus") for p in players):
        src["plus_minus_source"] = "nba_stats"
        return {"source": "nba_stats", "label": "NBA.com season totals"}

    season = src.get("season") or season_candidates()[0]
    cache = load_pm_cache(PLUSMINUS_CACHE)
    # Drop a cache from a different season so IDs never mix.
    if cache.get("season") and season and cache.get("season") != season:
        cache = {"season": season, "source": "", "games": {}}

    errors = []
    result = None
    try:
        print("Computing player plus-minus from official box scores (NBA CDN) …", flush=True)
        result = ingest_nba_cdn_plus_minus(season, as_of_iso, cache)
    except Exception as exc:
        errors.append(f"NBA CDN: {exc}")
        print(f"  NBA CDN plus-minus failed: {exc}", flush=True)

    if result is None:
        try:
            print("Computing player plus-minus from ESPN box scores …", flush=True)
            # Use a cache view that only looks at espn: keys so we don't mix backends.
            espn_cache = {
                "season": season,
                "source": "espn_box",
                "games": {
                    k: v
                    for k, v in (load_pm_cache(PLUSMINUS_CACHE).get("games") or {}).items()
                    if str(k).startswith("espn:")
                },
            }
            result = ingest_espn_plus_minus(season, as_of_iso, espn_cache)
        except Exception as exc:
            errors.append(f"ESPN box: {exc}")
            print(f"  ESPN plus-minus failed: {exc}", flush=True)

    if result is None:
        src["plus_minus_source"] = "none"
        print("  Plus-minus could not be computed; that component will be omitted.", flush=True)
        if errors:
            print("  " + " | ".join(errors), flush=True)
        return {"source": "none", "label": None, "errors": errors}

    allow_ids = result["source"] == "nba_cdn" and src.get("source") == "stats.nba.com"
    match = attach_boxscore_plus_minus(players, result["games"], allow_nba_ids=allow_ids)
    src["plus_minus_source"] = result["source"]
    print(
        f"  Plus-minus source: {result['label']} — "
        f"{result['games_used']}/{result['games_wanted']} games "
        f"({result['fetched']} fetched, {result.get('failed', 0)} failed); "
        f"matched {match['matched_id']} by id, {match['matched_name']} by name, "
        f"{match['unmatched']} unmatched (set to 0).",
        flush=True,
    )
    return {**result, **match}


def nba_result_rows(payload: dict) -> tuple[list[str], list[list]]:
    rs = payload["resultSets"][0]
    return rs["headers"], rs["rowSet"]


def fetch_nba(season: str) -> dict:
    params = {
        "College": "",
        "Conference": "",
        "Country": "",
        "DateFrom": "",
        "DateTo": "",
        "Division": "",
        "DraftPick": "",
        "DraftYear": "",
        "GameScope": "",
        "GameSegment": "",
        "Height": "",
        "ISTRound": "",
        "LastNGames": "0",
        "LeagueID": "00",
        "Location": "",
        "MeasureType": "Base",
        "Month": "0",
        "OpponentTeamID": "0",
        "Outcome": "",
        "PORound": "0",
        "PaceAdjust": "N",
        "PerMode": "Totals",
        "Period": "0",
        "PlayerExperience": "",
        "PlayerPosition": "",
        "PlusMinus": "N",
        "Rank": "N",
        "Season": season,
        "SeasonSegment": "",
        "SeasonType": "Regular Season",
        "ShotClockRange": "",
        "StarterBench": "",
        "TeamID": "0",
        "VsConference": "",
        "VsDivision": "",
        "Weight": "",
    }
    player_url = "https://stats.nba.com/stats/leaguedashplayerstats?" + urllib.parse.urlencode(params)
    team_params = {
        "Conference": "",
        "DateFrom": "",
        "DateTo": "",
        "Division": "",
        "GameScope": "",
        "GameSegment": "",
        "Height": "",
        "ISTRound": "",
        "LastNGames": "0",
        "LeagueID": "00",
        "Location": "",
        "MeasureType": "Base",
        "Month": "0",
        "OpponentTeamID": "0",
        "Outcome": "",
        "PORound": "0",
        "PaceAdjust": "N",
        "PerMode": "Totals",
        "Period": "0",
        "PlayerExperience": "",
        "PlayerPosition": "",
        "PlusMinus": "N",
        "Rank": "N",
        "Season": season,
        "SeasonSegment": "",
        "SeasonType": "Regular Season",
        "ShotClockRange": "",
        "StarterBench": "",
        "TeamID": "0",
        "TwoWay": "0",
        "VsConference": "",
        "VsDivision": "",
    }
    team_url = "https://stats.nba.com/stats/leaguedashteamstats?" + urllib.parse.urlencode(team_params)
    standings_url = (
        "https://stats.nba.com/stats/leaguestandingsv3?"
        + urllib.parse.urlencode(
            {
                "GroupBy": "Conf",
                "LeagueID": "00",
                "Season": season,
                "SeasonType": "Regular Season",
                "Section": "overall",
            }
        )
    )
    players, players_raw = http_get_json(player_url, NBA_HEADERS)
    teams, teams_raw = http_get_json(team_url, NBA_HEADERS)
    try:
        standings, standings_raw = http_get_json(standings_url, NBA_HEADERS)
    except RuntimeError:
        standings, standings_raw = None, b""

    p_headers, p_rows = nba_result_rows(players)
    t_headers, t_rows = nba_result_rows(teams)
    if not p_rows or not t_rows:
        raise RuntimeError(f"NBA.com returned empty rows for {season}")
    return {
        "source": "stats.nba.com",
        "source_label": "NBA.com Stats API (stats.nba.com leaguedashplayerstats + leaguedashteamstats, Regular Season totals)",
        "source_url": "https://www.nba.com/stats",
        "season": season,
        "players_headers": p_headers,
        "players_rows": p_rows,
        "teams_headers": t_headers,
        "teams_rows": t_rows,
        "standings": standings,
        "_raw": {
            "players": players_raw,
            "teams": teams_raw,
            "standings": standings_raw,
        },
    }


def _num(v, default=0.0):
    if v is None or v == "":
        return default
    try:
        return float(v)
    except (TypeError, ValueError):
        return default


def normalize_nba(bundle: dict) -> tuple[list[dict], list[dict]]:
    ph = {h: i for i, h in enumerate(bundle["players_headers"])}
    th = {h: i for i, h in enumerate(bundle["teams_headers"])}
    teams = []
    team_by_id = {}
    for row in bundle["teams_rows"]:
        rec = {
            "team_id": row[th["TEAM_ID"]],
            "name": row[th["TEAM_NAME"]],
            "gp": int(_num(row[th["GP"]])),
            "w": int(_num(row[th["W"]])),
            "l": int(_num(row[th["L"]])),
            "wp": _num(row[th["W_PCT"]]),
            "diff": (_num(row[th["PLUS_MINUS"]]) / _num(row[th["GP"]]))
            if _num(row[th["GP"]])
            else 0.0,
        }
        teams.append(rec)
        team_by_id[rec["team_id"]] = rec

    # Prefer official standings names / win% when present.
    if bundle.get("standings"):
        sh, srows = nba_result_rows(bundle["standings"])
        si = {h: i for i, h in enumerate(sh)}
        for row in srows:
            tid = row[si["TeamID"]]
            name = f"{row[si['TeamCity']]} {row[si['TeamName']]}"
            wp = _num(row[si["WinPCT"]])
            if tid in team_by_id:
                team_by_id[tid]["name"] = name
                team_by_id[tid]["wp"] = wp
                team_by_id[tid]["w"] = int(_num(row[si["WINS"]]))
                team_by_id[tid]["l"] = int(_num(row[si["LOSSES"]]))
                if "DiffPointsPG" in si and row[si["DiffPointsPG"]] not in (None, ""):
                    team_by_id[tid]["diff"] = _num(row[si["DiffPointsPG"]])

    players = []
    for row in bundle["players_rows"]:
        team_id = row[ph["TEAM_ID"]]
        team = team_by_id.get(team_id)
        if not team:
            continue
        mins = _num(row[ph["MIN"]])
        gp = int(_num(row[ph["GP"]]))
        fga = _num(row[ph["FGA"]])
        fta = _num(row[ph["FTA"]])
        pts = _num(row[ph["PTS"]])
        players.append(
            {
                "id": row[ph["PLAYER_ID"]],
                "name": row[ph["PLAYER_NAME"]],
                "team": row[ph["TEAM_ABBREVIATION"]],
                "team_name": team["name"],
                "team_id": team_id,
                "gp": gp,
                "min": mins,
                "pts": pts,
                "reb": _num(row[ph["REB"]]),
                "ast": _num(row[ph["AST"]]),
                "stl": _num(row[ph["STL"]]),
                "blk": _num(row[ph["BLK"]]),
                "fg3m": _num(row[ph["FG3M"]]),
                "tov": _num(row[ph["TOV"]]),
                "fga": fga,
                "fta": fta,
                "plus_minus": _num(row[ph["PLUS_MINUS"]]),
                "has_plus_minus": True,
                "team_wp": team["wp"],
                "team_diff": team.get("diff", 0.0),
            }
        )
    return players, teams


def espn_season_year(season: str) -> int:
    # "2026-27" -> 2027 (ESPN uses the ending calendar year)
    start = int(season.split("-")[0])
    return start + 1


def fetch_espn(season: str) -> dict:
    year = espn_season_year(season)
    athletes = []
    page = 1
    while True:
        url = (
            "https://site.web.api.espn.com/apis/common/v3/sports/basketball/nba/"
            "statistics/byathlete?"
            + urllib.parse.urlencode(
                {
                    "region": "us",
                    "lang": "en",
                    "contentorigin": "espn",
                    "isqualified": "false",
                    "page": str(page),
                    "limit": "200",
                    "sort": "general.minutes:desc",
                    "season": str(year),
                    "seasontype": "2",
                }
            )
        )
        data, raw = http_get_json(url, ESPN_HEADERS)
        batch = data.get("athletes") or []
        categories = data.get("categories") or []
        if page == 1:
            first_raw = raw
            cat_meta = categories
        if not batch:
            break
        athletes.extend(batch)
        pages = (data.get("pagination") or {}).get("pages") or 1
        if page >= int(pages):
            break
        page += 1
        if page > 8:
            break

    standings_url = "https://site.api.espn.com/apis/v2/sports/basketball/nba/standings"
    standings, standings_raw = http_get_json(standings_url, ESPN_HEADERS)

    if not athletes:
        raise RuntimeError(f"ESPN returned no athletes for season {season}")
    return {
        "source": "espn.com",
        "source_label": "ESPN public API (site.web.api.espn.com statistics/byathlete + standings, Regular Season)",
        "source_url": "https://www.espn.com/nba/stats",
        "season": season,
        "athletes": athletes,
        "categories": cat_meta,
        "standings": standings,
        "_raw": {"athletes_page1": first_raw, "standings": standings_raw},
    }


def _espn_cat_map(categories: list) -> dict[str, dict[str, int]]:
    out = {}
    for cat in categories:
        name = cat.get("name")
        names = cat.get("names") or []
        out[name] = {n: i for i, n in enumerate(names)}
    return out


def _espn_stat(entry, cat_name, stat_name, index_map):
    cats = entry.get("categories") or []
    block = None
    for c in cats:
        if c.get("name") == cat_name:
            block = c
            break
    if not block:
        return 0.0
    idx = index_map.get(cat_name, {}).get(stat_name)
    if idx is None:
        return 0.0
    totals = block.get("totals") or []
    if idx >= len(totals):
        return 0.0
    return _num(totals[idx])


def _parse_espn_standings(standings: dict) -> dict[str, dict]:
    teams = {}

    def walk(node):
        if isinstance(node, dict):
            if "standings" in node and isinstance(node["standings"], dict):
                entries = node["standings"].get("entries") or []
                for e in entries:
                    team = e.get("team") or {}
                    abbr = team.get("abbreviation")
                    display = team.get("displayName") or team.get("name") or abbr
                    rec = {
                        "name": display,
                        "abbr": abbr,
                        "gp": 0,
                        "w": 0,
                        "l": 0,
                        "wp": 0.0,
                        "diff": 0.0,
                        "pf": None,
                        "pa": None,
                    }
                    avg_diff = None
                    for st in e.get("stats") or []:
                        name = (st.get("name") or "").lower()
                        abbr_s = (st.get("abbreviation") or "").upper()
                        val = st.get("value")
                        if name in ("wins",) or abbr_s == "W":
                            rec["w"] = int(_num(val))
                        elif name in ("losses",) or abbr_s == "L":
                            rec["l"] = int(_num(val))
                        elif name in ("winpercent", "winpercentage", "winpct") or abbr_s in ("PCT", "WIN%"):
                            rec["wp"] = _num(val)
                        elif name in ("gamesplayed", "games") or abbr_s == "GP":
                            rec["gp"] = int(_num(val))
                        elif name in (
                            "avgpointdifferential",
                            "pointdifferentialpergame",
                            "averagescoreddifferential",
                        ) or abbr_s in ("DIFF", "PD"):
                            # Prefer an already-averaged differential when ESPN provides one.
                            if "avg" in name or "pergame" in name:
                                avg_diff = _num(val)
                            elif avg_diff is None:
                                avg_diff = _num(val)
                        elif name in ("pointsfor", "pointsforavg", "avgpointsfor") or abbr_s in ("PF", "PTS"):
                            rec["pf"] = _num(val)
                        elif name in ("pointsagainst", "pointsagainstavg", "avgpointsagainst") or abbr_s in ("PA",):
                            rec["pa"] = _num(val)
                    if not rec["gp"]:
                        rec["gp"] = rec["w"] + rec["l"]
                    if rec["gp"] and not rec["wp"]:
                        rec["wp"] = rec["w"] / rec["gp"]
                    if avg_diff is not None and abs(avg_diff) < 80:
                        rec["diff"] = avg_diff
                    elif rec["pf"] is not None and rec["pa"] is not None:
                        raw = rec["pf"] - rec["pa"]
                        # Totals are typically hundreds of points; per-game diffs are small.
                        if rec["gp"] and abs(raw) > 80:
                            rec["diff"] = raw / rec["gp"]
                        else:
                            rec["diff"] = raw
                    if abbr:
                        teams[abbr] = rec
            for v in node.values():
                walk(v)
        elif isinstance(node, list):
            for v in node:
                walk(v)

    walk(standings)
    return teams


def normalize_espn(bundle: dict) -> tuple[list[dict], list[dict]]:
    index_map = _espn_cat_map(bundle["categories"])
    team_map = _parse_espn_standings(bundle["standings"])
    players = []
    for entry in bundle["athletes"]:
        ath = entry.get("athlete") or {}
        abbr = ath.get("teamShortName") or ""
        team_name = ath.get("teamName") or abbr
        rec = team_map.get(abbr)
        if rec:
            team_name = rec["name"]
            wp = rec["wp"]
            team_diff = rec.get("diff", 0.0)
        else:
            wp = 0.0
            team_diff = 0.0
        gp = int(_espn_stat(entry, "general", "gamesPlayed", index_map))
        mins = _espn_stat(entry, "general", "minutes", index_map)
        players.append(
            {
                "id": ath.get("id"),
                "name": ath.get("displayName") or "Unknown",
                "team": abbr,
                "team_name": team_name,
                "team_id": abbr,
                "gp": gp,
                "min": mins,
                "pts": _espn_stat(entry, "offensive", "points", index_map),
                "reb": _espn_stat(entry, "general", "rebounds", index_map),
                "ast": _espn_stat(entry, "offensive", "assists", index_map),
                "stl": _espn_stat(entry, "defensive", "steals", index_map),
                "blk": _espn_stat(entry, "defensive", "blocks", index_map),
                "fg3m": _espn_stat(entry, "offensive", "threePointFieldGoalsMade", index_map),
                "tov": _espn_stat(entry, "offensive", "turnovers", index_map),
                "fga": _espn_stat(entry, "offensive", "fieldGoalsAttempted", index_map),
                "fta": _espn_stat(entry, "offensive", "freeThrowsAttempted", index_map),
                "plus_minus": 0.0,
                "has_plus_minus": False,
                "team_wp": wp,
                "team_diff": team_diff,
            }
        )
    teams = list(team_map.values())
    if not teams:
        # Synthesize from unique player teams — win% will be 0, which is a last resort.
        seen = {}
        for p in players:
            seen[p["team"]] = {
                "name": p["team_name"],
                "abbr": p["team"],
                "gp": 0,
                "w": 0,
                "l": 0,
                "wp": 0.0,
                "diff": p.get("team_diff", 0.0),
            }
        teams = list(seen.values())
    return players, teams


def last_completed_slate_date() -> datetime | None:
    """Best-effort 'through games of' date from ESPN scoreboards, in CT."""
    today = now_ct().date()
    for delta in range(0, 14):
        d = today - timedelta(days=delta)
        url = (
            "https://site.api.espn.com/apis/site/v2/sports/basketball/nba/scoreboard?"
            + urllib.parse.urlencode({"dates": d.strftime("%Y%m%d")})
        )
        try:
            data, _ = http_get_json(url, ESPN_HEADERS, timeout=10, retries=2)
        except RuntimeError:
            continue
        events = data.get("events") or []
        completed = 0
        for ev in events:
            st = (ev.get("status") or {}).get("type") or {}
            if st.get("completed"):
                completed += 1
        if completed:
            return datetime(d.year, d.month, d.day, tzinfo=TZ)
    return None


def ts_pct(pts: float, fga: float, fta: float) -> float:
    denom = 2.0 * (fga + 0.44 * fta)
    if denom <= 0:
        return 0.0
    return pts / denom


def enrich(players: list[dict]) -> list[dict]:
    out = []
    for p in players:
        mins = p["min"]
        gp = p["gp"]
        mpg = (mins / gp) if gp else 0.0
        def per_min(val: float) -> float:
            return (val / mins) if mins else 0.0
        rec = dict(p)
        rec["mpg"] = mpg
        def per_game(val: float) -> float:
            return (val / gp) if gp else 0.0
        rec["pra"] = (p["pts"] or 0) + (p["reb"] or 0) + (p["ast"] or 0)
        rec["pts_pg"] = per_game(p["pts"])
        rec["reb_pg"] = per_game(p["reb"])
        rec["ast_pg"] = per_game(p["ast"])
        rec["stl_pg"] = per_game(p["stl"])
        rec["blk_pg"] = per_game(p["blk"])
        rec["fg3m_pg"] = per_game(p["fg3m"])
        rec["tov_pg"] = per_game(p["tov"])
        rec["pra_pg"] = per_game(rec["pra"])
        rec["pts_min"] = per_min(p["pts"])
        rec["reb_min"] = per_min(p["reb"])
        rec["ast_min"] = per_min(p["ast"])
        rec["stl_min"] = per_min(p["stl"])
        rec["blk_min"] = per_min(p["blk"])
        rec["fg3m_min"] = per_min(p["fg3m"])
        rec["tov_min"] = per_min(p["tov"])
        rec["pra_min"] = rec["pts_min"] + rec["reb_min"] + rec["ast_min"]
        rec["plus_min"] = per_min(p["plus_minus"]) if p.get("has_plus_minus") else 0.0
        rec["ts"] = ts_pct(p["pts"], p["fga"], p["fta"])
        rec["qualified"] = False  # set later, after the GP threshold is chosen
        out.append(rec)
    return out


def zscore_map(values: list[float]) -> list[float]:
    if len(values) < 2:
        return [0.0] * len(values)
    mu = statistics.mean(values)
    sd = statistics.pstdev(values)
    if sd == 0:
        return [0.0] * len(values)
    return [(v - mu) / sd for v in values]


def score_players(qualified: list[dict], use_plus_minus: bool) -> None:
    weights = dict(WEIGHTS)
    if not use_plus_minus:
        dropped = weights.pop("plus_min", 0.0)
        # Keep remaining signed weights on the same relative scale (do not silently
        # inflate team win%). The score is still a weighted z; document the drop.
        _ = dropped

    keys = list(weights.keys())
    columns = {k: zscore_map([p[k] for p in qualified]) for k in keys}
    for i, p in enumerate(qualified):
        components = {k: columns[k][i] for k in keys}
        p["components"] = components
        p["score"] = sum(weights[k] * components[k] for k in keys)


def top_n(players: list[dict], key: str, n: int = 10, reverse: bool = True) -> list[dict]:
    return sorted(players, key=lambda p: (-p[key] if reverse else p[key], p["name"]))[:n]


def slim(p: dict, extra: list[str] | None = None) -> dict:
    keys = [
        "name",
        "team",
        "team_name",
        "gp",
        "min",
        "mpg",
        "pts",
        "reb",
        "ast",
        "stl",
        "blk",
        "fg3m",
        "tov",
        "pra",
        "pts_pg",
        "reb_pg",
        "ast_pg",
        "stl_pg",
        "blk_pg",
        "fg3m_pg",
        "tov_pg",
        "pra_pg",
        "pts_min",
        "reb_min",
        "ast_min",
        "stl_min",
        "blk_min",
        "fg3m_min",
        "tov_min",
        "pra_min",
        "plus_min",
        "ts",
        "team_wp",
        "team_diff",
        "score",
        "has_plus_minus",
    ]
    if extra:
        keys.extend(extra)
    return {k: p[k] for k in keys if k in p}


def fmt_num(v: float, digits: int = 1) -> str:
    return f"{v:.{digits}f}"


def fmt_int(v) -> str:
    return str(int(round(float(v or 0))))


def fmt_pct(v: float, digits: int = 1) -> str:
    return f"{v * 100:.{digits}f}%"


def fmt_signed(v: float, digits: int = 1) -> str:
    return f"{v:+.{digits}f}"


RATE_DIGITS = 3


def fmt_rate(v: float) -> str:
    return fmt_num(v, RATE_DIGITS)


def fmt_signed_rate(v: float) -> str:
    return fmt_signed(v, RATE_DIGITS)


def cell(key: str, val, display: str, cls: str = "") -> str:
    klass = f' class="{cls}"' if cls else ""
    return f'<td data-key="{escape(key)}" data-val="{escape(str(val))}"{klass}>{display}</td>'


def player_cells(p: dict, rank: int) -> str:
    return (
        cell("rank", rank, str(rank), "col-rank")
        + cell("name", p["name"], escape(p["name"]), "col-player")
        + cell("team", p["team"], escape(p["team"]), "col-team")
        + cell("gp", p["gp"], str(p["gp"]))
        + cell("mpg", f'{p["mpg"]:.4f}', fmt_num(p["mpg"], 1))
    )


def th(key: str, label: str, typ: str, extra_class: str = "") -> str:
    cls = f' class="{extra_class}"' if extra_class else ""
    return (
        f'<th data-sort="{escape(key)}" data-type="{escape(typ)}" '
        f'data-label="{escape(label)}"{cls}>{escape(label)}</th>'
    )


SHARED_HEAD = (
    th("rank", "Rk", "number", "col-rank")
    + th("name", "Player", "text", "col-player")
    + th("team", "Team", "text", "col-team")
    + th("gp", "GP", "number")
    + th("mpg", "MPG", "number")
)


def plus_class(v: float) -> str:
    if v > 0:
        return "pos"
    if v < 0:
        return "neg"
    return ""


def table_html(table_id: str, default_sort: str, default_dir: str, head: str, rows: str, extra_attrs: str = "") -> str:
    return (
        f'<div class="table-wrap">\n'
        f'<table class="sortable" id="{escape(table_id)}" '
        f'data-default-sort="{escape(default_sort)}" data-default-dir="{escape(default_dir)}"{extra_attrs}>\n'
        f"<thead><tr>{head}</tr></thead>\n"
        f"<tbody>\n{rows}\n</tbody>\n"
        f"</table>\n</div>"
    )


def mvp_row(p: dict, rank: int, use_plus: bool) -> str:
    cells = player_cells(p, rank)
    cells += cell("score", f'{p["score"]:.6f}', fmt_signed(p["score"], 2))
    cells += cell("pts_pg", f'{p["pts_pg"]:.6f}', fmt_num(p["pts_pg"], 1))
    cells += cell("reb_pg", f'{p["reb_pg"]:.6f}', fmt_num(p["reb_pg"], 1))
    cells += cell("ast_pg", f'{p["ast_pg"]:.6f}', fmt_num(p["ast_pg"], 1))
    cells += cell("pts_min", f'{p["pts_min"]:.6f}', fmt_rate(p["pts_min"]))
    cells += cell("reb_min", f'{p["reb_min"]:.6f}', fmt_rate(p["reb_min"]))
    cells += cell("ast_min", f'{p["ast_min"]:.6f}', fmt_rate(p["ast_min"]))
    cells += cell("stl_min", f'{p["stl_min"]:.6f}', fmt_rate(p["stl_min"]))
    cells += cell("blk_min", f'{p["blk_min"]:.6f}', fmt_rate(p["blk_min"]))
    cells += cell("fg3m_min", f'{p["fg3m_min"]:.6f}', fmt_rate(p["fg3m_min"]))
    cells += cell("tov_min", f'{p["tov_min"]:.6f}', fmt_rate(p["tov_min"]))
    cells += cell("ts", f'{p["ts"]:.6f}', fmt_pct(p["ts"]))
    if use_plus:
        cells += cell("plus_min", f'{p["plus_min"]:.6f}', fmt_signed_rate(p["plus_min"]), plus_class(p["plus_min"]))
    cells += cell("team_wp", f'{p["team_wp"]:.6f}', fmt_pct(p["team_wp"]))
    cells += cell(
        "team_diff",
        f'{p["team_diff"]:.6f}',
        fmt_signed(p["team_diff"], 1),
        plus_class(p["team_diff"]),
    )
    return f'<tr data-orig-rank="{rank}">{cells}</tr>'


def cat_row(
    p: dict,
    rank: int,
    main_key: str,
    main_display: str,
    extras: list[tuple[str, str]],
    leading: list[tuple[str, str]] | None = None,
) -> str:
    cells = player_cells(p, rank)
    for key, display in leading or []:
        cells += cell(key, f'{float(p[key]):.6f}', display)
    cells += cell(main_key, f'{p[main_key]:.6f}', main_display)
    for key, display in extras:
        cls = plus_class(p[key]) if key in {"plus_min", "team_diff"} else ""
        cells += cell(key, f'{p[key]:.6f}', display, cls)
    return f'<tr data-orig-rank="{rank}">{cells}</tr>'


def build_payload(qualified: list[dict], teams: list[dict], meta: dict) -> dict:
    use_plus = meta["use_plus_minus"]
    ranked = sorted(qualified, key=lambda p: (-p["score"], p["name"]))
    for i, p in enumerate(ranked, 1):
        p["mvp_rank"] = i
    tables = {
        "mvp": [slim(p) | {"rank": p["mvp_rank"]} for p in ranked[:MVP_TABLE_N]],
        "pts_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "pts_min"), 1)],
        "reb_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "reb_min"), 1)],
        "ast_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "ast_min"), 1)],
        "stl_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "stl_min"), 1)],
        "blk_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "blk_min"), 1)],
        "fg3m_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "fg3m_min"), 1)],
        "tov_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "tov_min"), 1)],
        "pra_min": [slim(p) | {"rank": i} for i, p in enumerate(top_n(qualified, "pra_min"), 1)],
    }
    return {
        "season": meta["season"],
        "season_label": f'{meta["season"]} Regular Season',
        "as_of_games": meta["as_of_games"],
        "fetched_at": meta["fetched_at"],
        "timezone": "America/Chicago",
        "source": meta["source"],
        "source_label": meta["source_label"],
        "source_url": meta["source_url"],
        "filter": {
            "min_gp": meta["min_gp"],
            "min_mpg": MIN_MPG,
            "description": meta["filter_description"],
        },
        "formula": {
            "description": (
                "Among qualified players, each component is converted to a z-score "
                "(standard deviations from the qualified-player mean). Those z-scores "
                "are combined with even weights of 0.10 each (turnovers are −0.10 "
                "because lower is better). True shooting percentage is "
                "PTS / [2 × (FGA + 0.44 × FTA)]. Team win% is the player's current "
                "team's official regular-season winning percentage. Player plus-minus "
                "is the season total from NBA.com when available, otherwise the sum of "
                "official per-game plus-minus from box scores, then divided by minutes. "
                "Games played is used only for the qualification filter, not the score."
            ),
            "weights": WEIGHTS if use_plus else {k: v for k, v in WEIGHTS.items() if k != "plus_min"},
            "plus_minus_included": use_plus,
        },
        "league": {
            "team_gp_min": meta["team_gp_min"],
            "team_gp_max": meta["team_gp_max"],
            "players_in_source": meta["players_in_source"],
            "qualified_players": len(qualified),
        },
        "leader": slim(ranked[0]) if ranked else None,
        "tables": tables,
    }


def load_history() -> dict | None:
    """Read data/history.json if the daily (or local) tree has it. Never fetches."""
    candidates = []
    for path in (DATA_DIR / "history.json", ROOT / "data" / "history.json"):
        if path not in candidates:
            candidates.append(path)
    for path in candidates:
        if not path.exists():
            continue
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        if data.get("seasons"):
            return data
    return None


def history_row(rec: dict) -> str:
    season = rec["season"]
    start = season.split("-")[0]
    match = bool(rec.get("matches_actual"))
    tr_cls = "is-match" if match else ""
    cells = cell("season", start, season)
    cells += cell("name", rec["leader"], rec["leader"], "col-player")
    cells += cell("team", rec["team"], rec["team"], "col-team")
    cells += cell("score", f'{rec["score"]:.6f}', fmt_signed(rec["score"], 2))
    cells += cell("pts_pg", f'{rec["pts_pg"]:.6f}', fmt_num(rec["pts_pg"], 1))
    cells += cell("reb_pg", f'{rec["reb_pg"]:.6f}', fmt_num(rec["reb_pg"], 1))
    cells += cell("ast_pg", f'{rec["ast_pg"]:.6f}', fmt_num(rec["ast_pg"], 1))
    actual_cls = "col-actual is-match-cell" if match else "col-actual"
    cells += cell("actual_mvp", rec["actual_mvp"], rec["actual_mvp"], actual_cls)
    return f'<tr class="{tr_cls}" data-match="{str(match).lower()}">{cells}</tr>'


def render_history_section(payload: dict) -> str:
    history = payload.get("history") or {}
    seasons = history.get("seasons") or []
    if not seasons:
        return ""
    head = (
        th("season", "Season", "number")
        + th("name", "Leader", "text", "col-player")
        + th("team", "Team", "text", "col-team")
        + th("score", "MVP Score", "number")
        + th("pts_pg", "PTS", "number")
        + th("reb_pg", "REB", "number")
        + th("ast_pg", "AST", "number")
        + th("actual_mvp", "Actual MVP", "text", "col-actual")
    )
    rows = "\n".join(history_row(rec) for rec in seasons)
    first = history.get("first_season") or seasons[-1]["season"]
    last = history.get("last_season") or seasons[0]["season"]
    matches = history.get("matches_actual")
    if matches is None:
        matches = sum(1 for rec in seasons if rec.get("matches_actual"))
    mvp_src = history.get("actual_mvp_source") or "Basketball-Reference"
    mvp_url = history.get("actual_mvp_source_url") or "https://www.basketball-reference.com/awards/mvp.html"
    lede = (
        f"The #1 player in this site's MVP Score for each completed regular season from "
        f"{first} through {last}, using the same per-minute formula, 12+ GP / 20+ MPG filter, "
        f"and even weights as the table above. PTS, REB, and AST are per-game averages. "
        f"'Actual MVP' is the official award winner "
        f'(<a href="{escape(mvp_url)}">{escape(mvp_src)}</a>). '
        f"Highlighted rows with a checkmark are the {matches} of {len(seasons)} seasons "
        f"where the two agree. History starts in {first} because that is the first season "
        f"with official plus-minus and the other inputs this score uses; earlier seasons "
        f"are omitted rather than scored with a partial formula."
    )
    return (
        '\n<section class="category" id="history">\n'
        '  <header>\n'
        '    <h2>Past MVP Score Leaders</h2>\n'
        f'    <p class="lede">{lede}</p>\n'
        '  </header>\n'
        f'  {table_html("table-history", "season", "desc", head, rows)}\n'
        '  <p class="history-legend"><span class="swatch">&#10003;</span> Highlighted rows are seasons where this score\'s leader is also the official MVP.</p>\n'
        '</section>\n'
    )


def render_sections(payload: dict) -> str:
    use_plus = payload["formula"]["plus_minus_included"]
    tables = payload["tables"]

    def extras_for(p, keys):
        out = []
        for k in keys:
            if k == "ts":
                out.append((k, fmt_pct(p["ts"])))
            elif k == "team_wp":
                out.append((k, fmt_pct(p["team_wp"])))
            elif k == "team_diff":
                out.append((k, fmt_signed(p["team_diff"], 1)))
            elif k == "plus_min":
                out.append((k, fmt_signed_rate(p["plus_min"])))
            elif k.endswith("_min"):
                out.append((k, fmt_rate(p[k])))
            elif k.endswith("_pg"):
                out.append((k, fmt_num(p[k], 1)))
            elif k in {"pts", "reb", "ast", "stl", "blk", "fg3m", "tov", "pra"}:
                out.append((k, fmt_int(p[k])))
            else:
                out.append((k, fmt_num(p[k])))
        return out

    mvp_head = SHARED_HEAD + th("score", "MVP Score", "number")
    mvp_head += th("pts_pg", "PPG", "number")
    mvp_head += th("reb_pg", "RPG", "number")
    mvp_head += th("ast_pg", "APG", "number")
    mvp_head += th("pts_min", "PTS/min", "number")
    mvp_head += th("reb_min", "REB/min", "number")
    mvp_head += th("ast_min", "AST/min", "number")
    mvp_head += th("stl_min", "STL/min", "number")
    mvp_head += th("blk_min", "BLK/min", "number")
    mvp_head += th("fg3m_min", "3PM/min", "number")
    mvp_head += th("tov_min", "TOV/min", "number")
    mvp_head += th("ts", "TS%", "number")
    if use_plus:
        mvp_head += th("plus_min", "+/−/min", "number")
    mvp_head += th("team_wp", "Team W%", "number")
    mvp_head += th("team_diff", "Team +/−", "number")
    mvp_rows = "\n".join(mvp_row(p, p["rank"], use_plus) for p in tables["mvp"])

    categories = [
        (
            "pts_min",
            "points",
            "Points / minute",
            "Top 10 qualified players in points per minute. Season totals (PTS) and per-game averages (PPG) are shown for context.",
            "PTS/min",
            lambda p: fmt_rate(p["pts_min"]),
            "pts",
            "PTS",
            "pts_pg",
            "PPG",
            ["pra_min", "ts", "team_wp", "team_diff"],
            {"pra_min": "PRA/min", "ts": "TS%", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "reb_min",
            "rebounds",
            "Rebounds / minute",
            "Top 10 qualified players in rebounds per minute. Season totals (REB) and per-game averages (RPG) are shown for context.",
            "REB/min",
            lambda p: fmt_rate(p["reb_min"]),
            "reb",
            "REB",
            "reb_pg",
            "RPG",
            ["pra_min", "team_wp", "team_diff"],
            {"pra_min": "PRA/min", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "ast_min",
            "assists",
            "Assists / minute",
            "Top 10 qualified players in assists per minute. Season totals (AST) and per-game averages (APG) are shown for context.",
            "AST/min",
            lambda p: fmt_rate(p["ast_min"]),
            "ast",
            "AST",
            "ast_pg",
            "APG",
            ["tov_min", "pra_min", "team_wp", "team_diff"],
            {"tov_min": "TOV/min", "pra_min": "PRA/min", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "stl_min",
            "steals",
            "Steals / minute",
            "Top 10 qualified players in steals per minute. Season totals (STL) and per-game averages (SPG) are shown for context.",
            "STL/min",
            lambda p: fmt_rate(p["stl_min"]),
            "stl",
            "STL",
            "stl_pg",
            "SPG",
            ["blk_min", "team_wp", "team_diff"],
            {"blk_min": "BLK/min", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "blk_min",
            "blocks",
            "Blocks / minute",
            "Top 10 qualified players in blocks per minute. Season totals (BLK) and per-game averages (BPG) are shown for context.",
            "BLK/min",
            lambda p: fmt_rate(p["blk_min"]),
            "blk",
            "BLK",
            "blk_pg",
            "BPG",
            ["stl_min", "reb_min", "team_wp", "team_diff"],
            {"stl_min": "STL/min", "reb_min": "REB/min", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "fg3m_min",
            "threes",
            "3-pointers / minute",
            "Top 10 qualified players in made three-pointers per minute. Season totals (3PM) and per-game averages (3PG) are shown for context.",
            "3PM/min",
            lambda p: fmt_rate(p["fg3m_min"]),
            "fg3m",
            "3PM",
            "fg3m_pg",
            "3PG",
            ["pts_min", "ts", "team_wp", "team_diff"],
            {"pts_min": "PTS/min", "ts": "TS%", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "tov_min",
            "turnovers",
            "Turnovers / minute",
            "The 10 qualified players with the most turnovers per minute. Lower is better in the MVP score; this table is a category leaderboard for volume. Season totals (TOV) and per-game averages (TPG) are shown for context.",
            "TOV/min",
            lambda p: fmt_rate(p["tov_min"]),
            "tov",
            "TOV",
            "tov_pg",
            "TPG",
            ["ast_min", "pts_min", "team_wp", "team_diff"],
            {"ast_min": "AST/min", "pts_min": "PTS/min", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
        (
            "pra_min",
            "pra",
            "Points + Rebounds + Assists / minute",
            "Top 10 qualified players in combined points, rebounds, and assists per minute — a simple per-minute production rate. Season totals (PRA) and per-game averages (PRA/G) are shown for context.",
            "PRA/min",
            lambda p: fmt_rate(p["pra_min"]),
            "pra",
            "PRA",
            "pra_pg",
            "PRA/G",
            ["pts_min", "reb_min", "ast_min", "team_wp", "team_diff"],
            {"pts_min": "PTS/min", "reb_min": "REB/min", "ast_min": "AST/min", "team_wp": "Team W%", "team_diff": "Team +/−"},
        ),
    ]

    parts = []
    mvp_n = len(tables["mvp"])
    if mvp_n > 10:
        mvp_lede = (
            f"Top {mvp_n} by composite MVP Score (weighted z). "
            "The table shows the first 10 by default; use the button below to see the full list. "
            "PPG, RPG, and APG are shown for context; the score still uses per-minute rates. "
            "Click any column header to sort."
        )
        mvp_toggle = (
            f'<div class="table-toggle-wrap">\n'
            f'    <button type="button" class="table-toggle" data-table="table-mvp" '
            f'data-collapsed-label="Show top {mvp_n}" data-expanded-label="Show top 10" '
            f'aria-controls="table-mvp" aria-expanded="false">Show top {mvp_n}</button>\n'
            f'  </div>'
        )
        mvp_table_attrs = ' data-row-limit="10"'
    else:
        mvp_lede = (
            "Top 10 by composite MVP Score (weighted z). PPG, RPG, and APG are shown for context; "
            "the score still uses per-minute rates. Click any column header to sort."
        )
        mvp_toggle = ""
        mvp_table_attrs = ""

    parts.append(
        f'''
<section class="category" id="mvp">
  <header>
    <h2>MVP Race</h2>
    <p class="lede">{mvp_lede}</p>
  </header>
  {table_html("table-mvp", "score", "desc", mvp_head, mvp_rows, extra_attrs=mvp_table_attrs)}
  {mvp_toggle}
</section>
'''
    )
    hist_html = render_history_section(payload)
    if hist_html:
        parts.append(hist_html)
    for key, anchor, title, lede, main_label, main_fmt, total_key, total_label, pg_key, pg_label, extra_keys, extra_labels in categories:
        head = SHARED_HEAD
        head += th(total_key, total_label, "number")
        head += th(pg_key, pg_label, "number")
        head += th(key, main_label, "number")
        for ek in extra_keys:
            head += th(ek, extra_labels[ek], "number")
        rows = []
        for p in tables[key]:
            extras = extras_for(p, extra_keys)
            leading = extras_for(p, [total_key, pg_key])
            rows.append(cat_row(p, p["rank"], key, main_fmt(p), extras, leading=leading))
        parts.append(
            f'''
<section class="category" id="{anchor}">
  <header>
    <h2>{escape(title)}</h2>
    <p class="lede">{escape(lede)}</p>
  </header>
  {table_html("table-" + key, key, "desc", head, "\n".join(rows))}
</section>
'''
        )
    return "\n".join(parts)


def render_page(payload: dict, css_href: str | None, js_href: str | None, inline_css: str | None, inline_js: str | None) -> str:
    leader = payload["leader"]
    filt = payload["filter"]
    fetched = datetime.fromisoformat(payload["fetched_at"]).astimezone(TZ)
    hour = fetched.hour % 12 or 12
    ampm = "AM" if fetched.hour < 12 else "PM"
    fetched_label = f"{fetched.strftime('%b')} {fetched.day}, {fetched.year}, {hour}:{fetched.minute:02d} {ampm} CT"
    as_of = payload["as_of_games"]
    use_plus = payload["formula"]["plus_minus_included"]
    weights = payload["formula"]["weights"]

    weight_items = []
    for k, w in weights.items():
        sign = "" if w > 0 else ""
        weight_items.append(
            f'<li><span>{w:+.2f}</span> {escape(WEIGHT_LABELS[k])}</li>'
        )

    plus_note = ""
    if not use_plus:
        plus_note = (
            " Plus-minus was not available from this data source, so that component "
            "is omitted from the score."
        )

    history_toc = '<a href="#history">History</a>\n        ' if payload.get("history") else ""
    hist_caveat = ""
    if payload.get("history"):
        hist = payload["history"]
        hist_caveat = (
            "<li>Past MVP Score Leaders cover completed regular seasons from "
            f'{escape(hist.get("first_season", ""))} through {escape(hist.get("last_season", ""))}. '
            f'{escape(hist.get("notes") or "")} Official MVP winners are from '
            f'<a href="{escape(hist.get("actual_mvp_source_url") or "https://www.basketball-reference.com/awards/mvp.html")}">'
            f'{escape(hist.get("actual_mvp_source") or "Basketball-Reference")}</a>.</li>'
        )

    leader_html = ""

    if leader:
        leader_html = f'''
<div class="leader">
  <div class="card leader-card">
    <p class="leader-label">Composite leader</p>
    <p class="leader-name">{escape(leader["name"])}</p>
    <p class="leader-team">{escape(leader["team_name"])} · {escape(leader["team"])} · {leader["gp"]} GP, {fmt_num(leader["mpg"])} MPG</p>
    <div class="leader-stats">
      <div class="stat-block"><span class="n">{fmt_signed(leader["score"], 2)}</span><span class="l">MVP Score</span></div>
      <div class="stat-block"><span class="n">{fmt_num(leader["pts_pg"], 1)}</span><span class="l">PPG</span></div>
      <div class="stat-block"><span class="n">{fmt_rate(leader["pts_min"])}</span><span class="l">PTS / min</span></div>
      <div class="stat-block"><span class="n">{fmt_num(leader["reb_pg"], 1)}</span><span class="l">RPG</span></div>
      <div class="stat-block"><span class="n">{fmt_rate(leader["reb_min"])}</span><span class="l">REB / min</span></div>
      <div class="stat-block"><span class="n">{fmt_num(leader["ast_pg"], 1)}</span><span class="l">APG</span></div>
      <div class="stat-block"><span class="n">{fmt_rate(leader["ast_min"])}</span><span class="l">AST / min</span></div>
      <div class="stat-block"><span class="n">{fmt_pct(leader["ts"])}</span><span class="l">TS%</span></div>
      <div class="stat-block"><span class="n">{fmt_pct(leader["team_wp"])}</span><span class="l">Team W%</span></div>
      <div class="stat-block"><span class="n {plus_class(leader["team_diff"])}">{fmt_signed(leader["team_diff"], 1)}</span><span class="l">Team +/−</span></div>
    </div>
  </div>
  <div class="card formula">
    <h2>How the MVP Score works</h2>
    <p>{escape(payload["formula"]["description"])}{plus_note}</p>
    <ul class="weights">
      {''.join(weight_items)}
    </ul>
  </div>
</div>
'''

    sections = render_sections(payload)
    # fix accidental escaped newlines from join typo
    sections = sections.replace("\\n", "\n")

    css_tag = f'<style>\n{inline_css}\n</style>' if inline_css is not None else f'<link rel="stylesheet" href="{escape(css_href)}">'
    js_tag = f'<script>\n{inline_js}\n</script>' if inline_js is not None else f'<script src="{escape(js_href)}" defer></script>'

    return f'''<!DOCTYPE html>
<html lang="en">
<head>
  <!-- Google Tag Manager -->
  <script async src="https://www.googletagmanager.com/gtm.js?id=GTM-5Q7QW5PJ"></script>
  <script>
    window.dataLayer = window.dataLayer || [];
    function gtag(){{dataLayer.push(arguments);}}
    gtag('js', new Date());
    dataLayer.push({{'gtm.start': new Date().getTime(), event: 'gtm.js'}});
  </script>
  <!-- End Google Tag Manager -->
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>NBA MVP Race · {escape(payload["season_label"])}</title>
  <meta name="description" content="Per-minute NBA MVP tracker for the {escape(payload['season_label'])}, using official box-score rates plus team winning percentage.">
  {css_tag}
</head>
<body>
  <header class="site-header">
    <div class="wrap">
      <p class="kicker">Per-minute tracker</p>
      <h1>NBA MVP Race</h1>
      <p class="subtitle">{escape(payload["season_label"])} · Through games of {escape(as_of)}</p>
      <div class="meta-row">
        <span class="chip">Source: <strong><a href="{escape(payload["source_url"])}">{escape(payload["source_label"].split("(")[0].strip())}</a></strong></span>
        <span class="chip">Fetched: <strong>{escape(fetched_label)}</strong></span>
        <span class="chip">Filter: <strong>{payload["filter"]["min_gp"]}+ GP, {MIN_MPG:.0f}+ MPG</strong></span>
        <span class="chip">Qualified: <strong>{payload["league"]["qualified_players"]} players</strong></span>
      </div>
      {leader_html}
    </div>
  </header>
  <nav class="toc-wrap" aria-label="Categories">
    <div class="wrap">
      <div class="toc">
        <a href="#mvp">MVP Race</a>
        {history_toc}<a href="#points">Points</a>
        <a href="#rebounds">Rebounds</a>
        <a href="#assists">Assists</a>
        <a href="#steals">Steals</a>
        <a href="#blocks">Blocks</a>
        <a href="#threes">Threes</a>
        <a href="#turnovers">Turnovers</a>
        <a href="#pra">PRA</a>
      </div>
    </div>
  </nav>
  <main class="wrap">
    {sections}
    <section class="caveats" id="notes">
      <h2>Filter, source, and caveats</h2>
      <p class="note">{escape(filt["description"])} Category tables are ranked by per-minute rate (counting stat ÷ minutes played) and also show season totals and per-game averages in their own columns. GP, MPG, TS%, and team win % are labeled as such.</p>
      <ul>
        <li>Data source: {escape(payload["source_label"])}. Numbers are not invented; if the primary source is unavailable the builder falls back to ESPN’s public API.</li>
        <li>Player plus-minus uses NBA.com season totals when that API is available. When it is not, the builder sums official plus-minus from each completed regular-season box score (cdn.nba.com, with an ESPN box-score fallback) and caches those games so daily updates only fetch new ones.</li>
        <li>As-of date for games: {escape(as_of)} (America/Chicago). Page generated {escape(fetched_label)}.</li>
        <li>This is an unofficial, transparent box-score model — not the official NBA MVP ballot. It does not include media votes, defense beyond steals/blocks/plus-minus, or a games-played credit in the score.</li>
        <li>Team win % and Team +/− use the player’s current team standing and that team’s average point differential per game. Mid-season trades can therefore assign a new team’s record to earlier production.</li>
        <li>Early-season samples remain noisy even with the {payload['filter']['min_gp']}-game / {MIN_MPG:.0f}-MPG filter. Per-minute rates can still favor slightly lower-minute players inside the qualified set.</li>
        {hist_caveat}
      </ul>
    </section>
  </main>
  <footer>
    <div class="wrap">
      <p>Not affiliated with the NBA. Rebuild locally with <code>python3 build.py</code>.</p>
    </div>
  </footer>
  {js_tag}
</body>
</html>
'''


def write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def choose_min_gp(players: list[dict]) -> tuple[int, list[dict]]:
    """Prefer 12 GP; step down only if fewer than 10 players would qualify."""
    min_gp = DEFAULT_MIN_GP
    while min_gp >= 1:
        qualified = [
            p for p in players
            if p["gp"] >= min_gp and p["mpg"] >= MIN_MPG and p["min"] > 0
        ]
        if len(qualified) >= 10 or min_gp == 1:
            for p in players:
                p["qualified"] = p in qualified or (
                    p["gp"] >= min_gp and p["mpg"] >= MIN_MPG and p["min"] > 0
                )
            return min_gp, qualified
        min_gp -= 1
    return 1, []


def filter_description(min_gp: int, team_gp_min: int, team_gp_max: int) -> str:
    desc = (
        f"Qualified players have played at least {min_gp} games and averaged "
        f"at least {MIN_MPG:.0f} minutes per game. Teams have played "
        f"{team_gp_min}–{team_gp_max} games so far."
    )
    if min_gp < DEFAULT_MIN_GP:
        desc += (
            f" The usual {DEFAULT_MIN_GP}-game threshold was relaxed because fewer than 10 "
            "players had qualified this early in the season."
        )
    else:
        desc += (
            f" {min_gp} games is a stable sample bar "
            "(kept at 12 unless too few players qualify)."
        )
    return desc


def as_of_date() -> tuple[str, str]:
    """Label for 'Through <date>': last completed slate, else yesterday in America/Chicago."""
    yesterday = now_ct().date() - timedelta(days=1)
    as_of = yesterday
    try:
        completed = last_completed_slate_date()
        if completed:
            as_of = completed.date()
    except Exception as exc:
        print(f"  (as-of lookup fell back to yesterday: {exc})", flush=True)
    label = f"{as_of.strftime('%B')} {as_of.day}, {as_of.year}"
    return label, as_of.isoformat()


def load_static_assets() -> tuple[str, str]:
    """CSS/JS are embedded so this script is self-contained in the repo."""
    return STYLES_CSS.lstrip("\n"), APP_JS.lstrip("\n")


def load_from_cache(cache_dir: Path) -> tuple[list[dict], list[dict], dict]:
    """Load a previously saved NBA.com Stats API pull (no network)."""
    cache_dir = Path(cache_dir)
    players_path = cache_dir / "players_nba.json"
    teams_path = cache_dir / "teams_nba.json"
    if not players_path.exists() or not teams_path.exists():
        raise RuntimeError(f"Cache is missing players_nba.json or teams_nba.json in {cache_dir}")
    players_payload = json.loads(players_path.read_text(encoding="utf-8"))
    teams_payload = json.loads(teams_path.read_text(encoding="utf-8"))
    p_headers, p_rows = nba_result_rows(players_payload)
    t_headers, t_rows = nba_result_rows(teams_payload)
    if not p_rows or not t_rows:
        raise RuntimeError("Cached NBA.com data is empty")
    meta_file = cache_dir / "meta.json"
    cache_meta = json.loads(meta_file.read_text(encoding="utf-8")) if meta_file.exists() else {}
    season = cache_meta.get("season") or "2026-27"
    print(f"Using cached NBA.com data for {season} from {cache_dir} …", flush=True)
    bundle = {
        "source": cache_meta.get("source") or "stats.nba.com",
        "source_label": cache_meta.get("source_label")
        or "NBA.com Stats API (stats.nba.com leaguedashplayerstats + leaguedashteamstats, Regular Season totals)",
        "source_url": cache_meta.get("source_url") or "https://www.nba.com/stats",
        "season": season,
        "players_headers": p_headers,
        "players_rows": p_rows,
        "teams_headers": t_headers,
        "teams_rows": t_rows,
        "standings": None,
    }
    players, teams = normalize_nba(bundle)
    meta_src = {
        "source": bundle["source"],
        "source_label": bundle["source_label"],
        "source_url": bundle["source_url"],
        "season": season,
        "from_cache": True,
        "cache_meta": cache_meta,
    }
    return players, teams, meta_src


def load_season_data(source: str = "auto") -> tuple[list[dict], list[dict], dict]:
    """Fetch live regular-season data. source: auto | nba | espn."""
    source = (source or "auto").lower()
    if source not in {"auto", "nba", "espn"}:
        raise SystemExit(f"Unknown --source {source!r} (use auto, nba, or espn)")

    errors: list[str] = []
    seasons = season_candidates()

    if source in {"auto", "nba"}:
        for season in seasons:
            try:
                print(f"Trying NBA.com for {season} …", flush=True)
                bundle = fetch_nba(season)
                players, teams = normalize_nba(bundle)
                gps = [p["gp"] for p in players]
                if not gps or max(gps) < 5:
                    raise RuntimeError(f"{season} looks inactive (max GP={max(gps) if gps else 0})")
                meta_src = {
                    "source": bundle["source"],
                    "source_label": bundle["source_label"],
                    "source_url": bundle["source_url"],
                    "season": season,
                }
                return players, teams, meta_src
            except Exception as exc:
                errors.append(f"NBA.com {season}: {exc}")
                print(f"  failed: {exc}", flush=True)
        if source == "nba":
            raise RuntimeError("NBA.com failed:\n- " + "\n- ".join(errors))

    if source in {"auto", "espn"}:
        print("Falling back to ESPN …" if source == "auto" else "Trying ESPN …", flush=True)
        for season in seasons:
            try:
                print(f"Trying ESPN for {season} …", flush=True)
                bundle = fetch_espn(season)
                players, teams = normalize_espn(bundle)
                gps = [p["gp"] for p in players]
                if not gps or max(gps) < 5:
                    raise RuntimeError(f"{season} looks inactive (max GP={max(gps) if gps else 0})")
                meta_src = {
                    "source": bundle["source"],
                    "source_label": bundle["source_label"],
                    "source_url": bundle["source_url"],
                    "season": season,
                }
                return players, teams, meta_src
            except Exception as exc:
                errors.append(f"ESPN {season}: {exc}")
                print(f"  failed: {exc}", flush=True)
        if source == "espn":
            raise RuntimeError("ESPN failed:\n- " + "\n- ".join(errors))

    raise RuntimeError("Could not load NBA season data from NBA.com or ESPN:\n- " + "\n- ".join(errors))


def publish_site(dest: Path, files: dict[str, str]) -> None:
    """Write generated files atomically. Refuses to touch CNAME / README / build.py."""
    for rel in files:
        name = Path(rel).name
        if name in PROTECTED_NAMES or rel in PROTECTED_NAMES:
            raise RuntimeError(f"Refusing to overwrite protected file: {rel}")
    tmp_root = Path(tempfile.mkdtemp(prefix="wemby-mvp-"))
    try:
        for rel, content in files.items():
            path = tmp_root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        for rel in files:
            target = dest / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(tmp_root / rel, target)
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build the per-minute NBA MVP Race site.")
    parser.add_argument(
        "--source",
        choices=("auto", "nba", "espn"),
        default="auto",
        help="Stats source (default auto: NBA.com, then ESPN).",
    )
    parser.add_argument(
        "--cache",
        metavar="DIR",
        help="Load saved NBA.com JSON from DIR (players_nba.json + teams_nba.json) instead of fetching.",
    )
    args = parser.parse_args(argv)

    try:
        if args.cache:
            players_raw, teams, src = load_from_cache(Path(args.cache))
        else:
            players_raw, teams, src = load_season_data(source=args.source)
        cache_meta = src.get("cache_meta") or {}
        if src.get("from_cache") and cache_meta.get("as_of_games") and cache_meta.get("fetched_at"):
            as_of_games = cache_meta["as_of_games"]
            as_of_iso = cache_meta.get("as_of_iso") or ""
            fetched_at = datetime.fromisoformat(cache_meta["fetched_at"])
            if fetched_at.tzinfo is None:
                fetched_at = fetched_at.replace(tzinfo=TZ)
        else:
            fetched_at = now_ct()
            as_of_games, as_of_iso = as_of_date()

        ensure_plus_minus(players_raw, src, as_of_iso)
        players = enrich(players_raw)
        min_gp, qualified = choose_min_gp(players)
        if len(qualified) < 10:
            raise RuntimeError(
                f"Only {len(qualified)} qualified players at {min_gp}+ GP / {MIN_MPG:.0f}+ MPG; "
                "not enough to fill the top-10 tables. Existing site files were left unchanged."
            )

        use_plus = src.get("plus_minus_source") not in {None, "none"} and any(
            p.get("has_plus_minus") for p in qualified
        )
        score_players(qualified, use_plus_minus=use_plus)

        team_gps = [t["gp"] for t in teams if t.get("gp")]
        if not team_gps:
            team_gps = [p["gp"] for p in players if p["gp"]]

        meta = {
            **src,
            "as_of_games": as_of_games,
            "as_of_iso": as_of_iso,
            "fetched_at": fetched_at.isoformat(),
            "team_gp_min": min(team_gps),
            "team_gp_max": max(team_gps),
            "players_in_source": len(players),
            "use_plus_minus": use_plus,
            "min_gp": min_gp,
            "filter_description": filter_description(min_gp, min(team_gps), max(team_gps)),
        }
        payload = build_payload(qualified, teams, meta)
        history = load_history()
        if history:
            payload["history"] = history
        css, js = load_static_assets()
        page = render_page(payload, "styles.css", "app.js", None, None)
        files = {
            "index.html": page,
            "styles.css": css,
            "app.js": js,
            "data.js": "window.MVP_DATA = " + json.dumps(payload, ensure_ascii=False) + ";\n",
            "data/mvp.json": json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
        }
    except Exception as exc:
        print(f"\nBUILD FAILED — existing site files were not modified.\n{exc}", file=sys.stderr)
        return 1

    publish_site(SITE, files)

    leader = payload["leader"]
    print("\n=== Build complete ===")
    print(f"Season:     {payload['season_label']}")
    print(f"Source:     {payload['source_label']}")
    print(f"Through:    {as_of_games} (America/Chicago)")
    hour = fetched_at.hour % 12 or 12
    ampm = "AM" if fetched_at.hour < 12 else "PM"
    print(f"Fetched:    {fetched_at.strftime('%Y-%m-%d')} {hour}:{fetched_at.strftime('%M')} {ampm} CT")
    print(f"Filter:     {min_gp}+ GP, {MIN_MPG:.0f}+ MPG ({len(qualified)} qualified / {len(players)} in source)")
    print(f"Composite #: {leader['name']} ({leader['team']})  score={leader['score']:+.3f}")
    print(f"            {leader['pts_min']:.3f} PTS/min  {leader['reb_min']:.3f} REB/min  {leader['ast_min']:.3f} AST/min  {leader['blk_min']:.3f} BLK/min")
    print(f"Plus-minus: {src.get('plus_minus_source') or 'unknown'}  (included={use_plus})")
    print("Wrote:")
    for rel in SITE_OUTPUTS:
        print(f"            {SITE / rel}")
    return 0

STYLES_CSS = r"""
/* NBA MVP Race — self-contained, no external fonts or libraries */
:root {
  --bg: #0a0c10;
  --bg-elev: #12161e;
  --bg-elev-2: #181d27;
  --bg-row: #141822;
  --bg-row-alt: #10141c;
  --bg-sticky: #1a2030;
  --line: #2a3140;
  --line-soft: #222834;
  --text: #e9edf3;
  --muted: #8b95a8;
  --faint: #6a7384;
  --gold: #e4b54a;
  --gold-dim: #b8892a;
  --gold-soft: rgba(228, 181, 74, 0.14);
  --blue: #7eb6ff;
  --green: #3ecf8e;
  --red: #ff6b6b;
  --shadow: 0 12px 40px rgba(0, 0, 0, 0.35);
  --radius: 14px;
  --font: ui-sans-serif, system-ui, -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
  --mono: ui-monospace, "SF Mono", Menlo, Consolas, monospace;
  --max: 1280px;
}

*, *::before, *::after { box-sizing: border-box; }

html {
  scroll-behavior: smooth;
  background: var(--bg);
}

body {
  margin: 0;
  font-family: var(--font);
  color: var(--text);
  background:
    radial-gradient(1200px 500px at 10% -10%, rgba(228, 181, 74, 0.08), transparent 55%),
    radial-gradient(900px 500px at 100% 0%, rgba(126, 182, 255, 0.06), transparent 50%),
    var(--bg);
  line-height: 1.5;
  min-height: 100vh;
}

a { color: var(--blue); text-decoration: none; }
a:hover { text-decoration: underline; }

.wrap {
  width: min(var(--max), calc(100% - 32px));
  margin: 0 auto;
}

/* Header */
.site-header {
  padding: 2.25rem 0 1.5rem;
  border-bottom: 1px solid var(--line-soft);
}

.kicker {
  display: inline-block;
  font-size: 0.72rem;
  letter-spacing: 0.16em;
  text-transform: uppercase;
  color: var(--gold);
  font-weight: 700;
  margin: 0 0 0.55rem;
}

h1 {
  font-size: clamp(1.8rem, 4vw, 2.6rem);
  line-height: 1.15;
  letter-spacing: -0.03em;
  margin: 0 0 0.4rem;
  font-weight: 700;
}

.subtitle {
  margin: 0;
  color: var(--muted);
  font-size: 1.05rem;
}

.meta-row {
  display: flex;
  flex-wrap: wrap;
  gap: 0.5rem;
  margin-top: 1.15rem;
}

.chip {
  display: inline-flex;
  align-items: center;
  gap: 0.4rem;
  background: var(--bg-elev);
  border: 1px solid var(--line);
  border-radius: 999px;
  padding: 0.28rem 0.75rem;
  font-size: 0.8rem;
  color: var(--muted);
}

.chip strong {
  color: var(--text);
  font-weight: 650;
}

/* Leader card */
.leader {
  display: grid;
  grid-template-columns: 1fr;
  gap: 1rem;
  margin: 1.5rem 0 0;
}

@media (min-width: 720px) {
  .leader { grid-template-columns: 1.1fr 0.9fr; }
}

.card {
  background: var(--bg-elev);
  border: 1px solid var(--line);
  border-radius: var(--radius);
  padding: 1.15rem 1.25rem 1.25rem;
  box-shadow: var(--shadow);
}

.leader-card {
  background:
    linear-gradient(135deg, var(--gold-soft), transparent 42%),
    var(--bg-elev);
}

.leader-label {
  font-size: 0.72rem;
  letter-spacing: 0.14em;
  text-transform: uppercase;
  color: var(--gold);
  font-weight: 700;
  margin: 0 0 0.35rem;
}

.leader-name {
  font-size: clamp(1.5rem, 3vw, 2rem);
  font-weight: 700;
  letter-spacing: -0.03em;
  margin: 0;
}

.leader-team {
  color: var(--muted);
  margin: 0.15rem 0 0.85rem;
}

.leader-stats {
  display: flex;
  flex-wrap: wrap;
  gap: 0.85rem 1.25rem;
}

.stat-block .n {
  font-variant-numeric: tabular-nums;
  font-size: 1.35rem;
  font-weight: 700;
  letter-spacing: -0.02em;
}

.stat-block .l {
  display: block;
  font-size: 0.72rem;
  color: var(--faint);
  text-transform: uppercase;
  letter-spacing: 0.08em;
}

.formula h2,
.category h2 {
  font-size: 1.2rem;
  letter-spacing: -0.02em;
  margin: 0 0 0.45rem;
}

.formula p,
.note, .category .lede {
  margin: 0;
  color: var(--muted);
  font-size: 0.92rem;
}

.formula {
  margin-top: 0;
}

.weights {
  margin: 0.85rem 0 0;
  padding: 0;
  list-style: none;
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
  gap: 0.35rem 0.75rem;
  font-size: 0.82rem;
  font-variant-numeric: tabular-nums;
  color: var(--text);
}

.weights li span {
  color: var(--gold);
  font-weight: 700;
  margin-right: 0.3rem;
}

/* Sticky nav */
.toc-wrap {
  position: sticky;
  top: 0;
  z-index: 20;
  background: rgba(10, 12, 16, 0.92);
  backdrop-filter: blur(12px);
  border-bottom: 1px solid var(--line-soft);
  margin: 1.5rem 0 0;
}

.toc {
  display: flex;
  gap: 0.4rem;
  overflow-x: auto;
  padding: 0.7rem 0;
  scrollbar-width: thin;
}

.toc a {
  flex: 0 0 auto;
  color: var(--text);
  text-decoration: none;
  font-size: 0.8rem;
  font-weight: 650;
  padding: 0.32rem 0.7rem;
  border-radius: 999px;
  border: 1px solid var(--line);
  background: var(--bg-elev);
}

.toc a:hover {
  border-color: var(--gold-dim);
  color: var(--gold);
  text-decoration: none;
}

/* Sections */
.category {
  margin: 2rem 0;
}

.category header {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.4rem 1rem;
  margin-bottom: 0.7rem;
}

/* Tables */
.table-wrap {
  position: relative;
  overflow-x: auto;
  -webkit-overflow-scrolling: touch;
  border: 1px solid var(--line);
  border-radius: var(--radius);
  background: var(--bg-elev);
  scrollbar-width: thin;
  scrollbar-color: var(--line) transparent;
}

table {
  width: 100%;
  border-collapse: collapse;
  font-size: 0.84rem;
  font-variant-numeric: tabular-nums;
}

#table-mvp {
  min-width: 1340px;
}

thead th {
  position: sticky;
  top: 0;
  z-index: 2;
  background: var(--bg-sticky);
  color: var(--muted);
  font-size: 0.72rem;
  letter-spacing: 0.06em;
  text-transform: uppercase;
  font-weight: 700;
  text-align: right;
  padding: 0;
  border-bottom: 1px solid var(--line);
  white-space: nowrap;
}

thead th:first-child,
thead th.col-player,
thead th.col-team {
  text-align: left;
}

thead th button {
  appearance: none;
  background: transparent;
  border: 0;
  color: inherit;
  font: inherit;
  letter-spacing: inherit;
  text-transform: inherit;
  font-weight: inherit;
  width: 100%;
  padding: 0.62rem 0.48rem;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  justify-content: flex-end;
  gap: 0.3rem;
  text-align: inherit;
}

thead th:first-child button,
thead th.col-player button,
thead th.col-team button {
  justify-content: flex-start;
}

thead th button:hover,
thead th button:focus-visible {
  color: var(--gold);
  outline: none;
}

th[aria-sort="ascending"] button,
th[aria-sort="descending"] button {
  color: var(--gold);
}

.sort-ind {
  font-size: 0.7rem;
  opacity: 0.35;
  line-height: 1;
}

th[aria-sort] .sort-ind { opacity: 1; color: var(--gold); }

tbody td {
  padding: 0.55rem 0.48rem;
  text-align: right;
  border-bottom: 1px solid var(--line-soft);
  white-space: nowrap;
}

tbody tr:last-child td { border-bottom: 0; }

tbody tr:nth-child(odd) td { background: var(--bg-row); }
tbody tr:nth-child(even) td { background: var(--bg-row-alt); }

tbody tr:hover td { background: #1c2433; }

td.col-player, th.col-player { text-align: left; font-weight: 650; }
td.col-team, th.col-team { text-align: left; color: var(--muted); }

td.col-rank, th.col-rank { text-align: left; width: 3.2rem; }

td.col-rank {
  font-weight: 700;
  color: var(--muted);
}

tr[data-orig-rank="1"] td.col-rank { color: var(--gold); }
tr[data-orig-rank="2"] td.col-rank,
tr[data-orig-rank="3"] td.col-rank { color: #d8d8d8; }

td.col-player {
  position: sticky;
  left: 0;
  z-index: 1;
  box-shadow: 6px 0 8px -6px rgba(0,0,0,0.45);
}

thead th.col-player {
  position: sticky;
  left: 0;
  z-index: 3;
}

.pos { color: var(--green); }
.neg { color: var(--red); }

.sr-only {
  position: absolute;
  width: 1px;
  height: 1px;
  padding: 0;
  margin: -1px;
  overflow: hidden;
  clip: rect(0,0,0,0);
  border: 0;
}

footer {
  border-top: 1px solid var(--line-soft);
  padding: 2rem 0 3rem;
  color: var(--faint);
  font-size: 0.82rem;
}

footer p { margin: 0 0 0.6rem; }

.caveats {
  margin: 2rem 0;
}

.caveats ul {
  margin: 0.5rem 0 0;
  padding-left: 1.15rem;
  color: var(--muted);
  font-size: 0.9rem;
}

.caveats li { margin: 0.3rem 0; }


.table-toggle-wrap {
  display: flex;
  justify-content: center;
  margin-top: 0.85rem;
}

.table-toggle {
  appearance: none;
  background: var(--gold-soft);
  color: var(--gold);
  border: 1px solid var(--gold-dim);
  border-radius: 999px;
  padding: 0.5rem 1.2rem;
  font: inherit;
  font-size: 0.85rem;
  font-weight: 650;
  letter-spacing: 0.01em;
  cursor: pointer;
}

.table-toggle:hover,
.table-toggle:focus-visible {
  border-color: var(--gold);
  background: rgba(228, 181, 74, 0.22);
  color: var(--text);
  outline: none;
}

#table-mvp[data-row-limit="10"]:not([data-expanded]) tbody tr:nth-child(n+11) {
  display: none;
}


#table-history {
  min-width: 820px;
}

#table-history tr.is-match td {
  background: rgba(228, 181, 74, 0.10);
}

#table-history tr.is-match:nth-child(even) td {
  background: rgba(228, 181, 74, 0.07);
}

#table-history tr.is-match:hover td {
  background: rgba(228, 181, 74, 0.18);
}

#table-history td.is-match-cell::after {
  content: " \2713";
  color: var(--gold);
  font-weight: 700;
}

.history-legend {
  margin: 0.65rem 0 0;
  color: var(--muted);
  font-size: 0.82rem;
}

.history-legend .swatch {
  color: var(--gold);
  font-weight: 700;
  margin-right: 0.2rem;
}

@media (max-width: 600px) {
  .wrap { width: min(var(--max), calc(100% - 20px)); }
  table { font-size: 0.8rem; }
  #table-mvp { min-width: 1200px; }
  #table-history { min-width: 720px; }
  thead th button, tbody td { padding-left: 0.45rem; padding-right: 0.45rem; }
}
"""

APP_JS = r"""
(function () {
  "use strict";

  function compareValues(a, b, type, dir) {
    var mult = dir === "asc" ? 1 : -1;
    if (type === "number") {
      var an = parseFloat(a);
      var bn = parseFloat(b);
      if (isNaN(an) && isNaN(bn)) return 0;
      if (isNaN(an)) return 1;
      if (isNaN(bn)) return -1;
      if (an === bn) return 0;
      return an < bn ? -1 * mult : 1 * mult;
    }
    var as = (a || "").toString();
    var bs = (b || "").toString();
    return as.localeCompare(bs, "en", { sensitivity: "base" }) * mult;
  }

  function indicator(dir) {
    return dir === "asc" ? "▲" : "▼";
  }

  function clearSortState(table) {
    var ths = table.querySelectorAll("thead th");
    for (var i = 0; i < ths.length; i++) {
      ths[i].removeAttribute("aria-sort");
      var ind = ths[i].querySelector(".sort-ind");
      if (ind) ind.textContent = "↕";
    }
  }

  function sortTable(table, th, opts) {
    var key = th.getAttribute("data-sort");
    var type = th.getAttribute("data-type") || "text";
    var current = th.getAttribute("aria-sort");
    var dir;
    if (opts && opts.dir) {
      dir = opts.dir;
    } else if (current === "descending") {
      dir = "asc";
    } else if (current === "ascending") {
      dir = "desc";
    } else {
      dir = th.getAttribute("data-default-dir") || (type === "number" ? "desc" : "asc");
    }

    var tbody = table.querySelector("tbody");
    var rows = Array.prototype.slice.call(tbody.querySelectorAll("tr"));
    rows.sort(function (ra, rb) {
      var ca = ra.querySelector('[data-key="' + key + '"]');
      var cb = rb.querySelector('[data-key="' + key + '"]');
      var va = ca ? ca.getAttribute("data-val") : "";
      var vb = cb ? cb.getAttribute("data-val") : "";
      var primary = compareValues(va, vb, type, dir);
      if (primary !== 0) return primary;
      var na = ra.querySelector('[data-key="name"]');
      var nb = rb.querySelector('[data-key="name"]');
      return compareValues(
        na ? na.getAttribute("data-val") : "",
        nb ? nb.getAttribute("data-val") : "",
        "text",
        "asc"
      );
    });
    for (var i = 0; i < rows.length; i++) tbody.appendChild(rows[i]);

    clearSortState(table);
    th.setAttribute("aria-sort", dir === "asc" ? "ascending" : "descending");
    var ind = th.querySelector(".sort-ind");
    if (ind) ind.textContent = indicator(dir);
  }

  function enhanceTable(table) {
    var ths = table.querySelectorAll("thead th[data-sort]");
    for (var i = 0; i < ths.length; i++) {
      (function (th) {
        var label = (th.getAttribute("data-label") || th.textContent || "").trim();
        var btn = document.createElement("button");
        btn.type = "button";
        btn.innerHTML =
          '<span>' + label + '</span><span class="sort-ind" aria-hidden="true">↕</span>';
        th.textContent = "";
        th.appendChild(btn);
        btn.addEventListener("click", function () {
          sortTable(table, th, null);
        });
      })(ths[i]);
    }

    var defaultKey = table.getAttribute("data-default-sort");
    var defaultDir = table.getAttribute("data-default-dir") || "desc";
    if (defaultKey) {
      var defTh = table.querySelector('thead th[data-sort="' + defaultKey + '"]');
      if (defTh) sortTable(table, defTh, { dir: defaultDir });
    }
  }

  function enhanceToggle(button) {
    var tableId = button.getAttribute("data-table");
    var table = document.getElementById(tableId);
    if (!table) return;
    var collapsedLabel = button.getAttribute("data-collapsed-label") || "Show top 100";
    var expandedLabel = button.getAttribute("data-expanded-label") || "Show top 10";

    function sync() {
      var expanded = table.getAttribute("data-expanded") === "true";
      button.textContent = expanded ? expandedLabel : collapsedLabel;
      button.setAttribute("aria-expanded", expanded ? "true" : "false");
    }

    button.addEventListener("click", function () {
      if (table.getAttribute("data-expanded") === "true") {
        table.removeAttribute("data-expanded");
      } else {
        table.setAttribute("data-expanded", "true");
      }
      sync();
    });
    sync();
  }

  function init() {
    var tables = document.querySelectorAll("table.sortable");
    for (var i = 0; i < tables.length; i++) enhanceTable(tables[i]);
    var toggles = document.querySelectorAll("button.table-toggle");
    for (var j = 0; j < toggles.length; j++) enhanceToggle(toggles[j]);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
"""

if __name__ == "__main__":
    sys.exit(main())
