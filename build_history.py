#!/usr/bin/env python3
"""Build data/history.json — past-season #1s under the current MVP Score.

Run from the repository root (once; the daily workflow should not run this):

    python3 build_history.py

Reuses the same fetch, qualification, and scoring code as build.py so historical
leaders are computed with the same formula as the current season. Official MVP
winners are taken from Basketball-Reference. Raw NBA.com pulls are cached under
a local cache directory so the script can be re-run without refetching.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
import urllib.request
from datetime import datetime
from html import unescape
from pathlib import Path

import build as mvp

# First season whose NBA.com leaguedashplayerstats payload includes official
# plus-minus (and the other box-score inputs the score uses) for every player.
FIRST_FULL_SEASON = "1996-97"
OFFICIAL_MVP_URL = "https://www.basketball-reference.com/awards/mvp.html"
CACHE_DIR = Path("/workspace/nba-mvp/cache/history")
HISTORY_PATH = mvp.ROOT / "data" / "history.json"


def season_start_year(season: str) -> int:
    return int(season.split("-")[0])


def season_label(start_year: int) -> str:
    return f"{start_year}-{str(start_year + 1)[2:]}"


def previous_completed_seasons(current: str | None = None) -> list[str]:
    """Completed regular seasons from FIRST_FULL_SEASON up to, but not including, current."""
    if current is None:
        current = mvp.season_candidates()[0]
    last = season_start_year(current) - 1
    first = season_start_year(FIRST_FULL_SEASON)
    return [season_label(y) for y in range(last, first - 1, -1)]


def cache_path(season: str) -> Path:
    return CACHE_DIR / f"{season}.json"


def slim_bundle(bundle: dict) -> dict:
    return {
        "source": bundle["source"],
        "source_label": bundle["source_label"],
        "source_url": bundle["source_url"],
        "season": bundle["season"],
        "players_headers": bundle["players_headers"],
        "players_rows": bundle["players_rows"],
        "teams_headers": bundle["teams_headers"],
        "teams_rows": bundle["teams_rows"],
        "standings": bundle["standings"],
    }


def load_cached_bundle(season: str) -> dict | None:
    path = cache_path(season)
    if not path.exists():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def save_cached_bundle(season: str, bundle: dict) -> None:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cache_path(season).write_text(
        json.dumps(slim_bundle(bundle), ensure_ascii=False) + "\n",
        encoding="utf-8",
    )


def plus_minus_coverage(bundle: dict) -> dict:
    headers = bundle["players_headers"]
    rows = bundle["players_rows"]
    if "PLUS_MINUS" not in headers:
        return {"present": False, "missing": len(rows), "total": len(rows)}
    idx = headers.index("PLUS_MINUS")
    missing = sum(1 for row in rows if row[idx] in (None, ""))
    return {"present": True, "missing": missing, "total": len(rows)}


def load_or_fetch_bundle(season: str, refresh: bool, timeout_retries: int = 4) -> dict:
    if not refresh:
        cached = load_cached_bundle(season)
        if cached:
            print(f"  {season}: using cached NBA.com pull", flush=True)
            return cached
    last_err: Exception | None = None
    for attempt in range(1, timeout_retries + 1):
        try:
            print(f"  {season}: fetching NBA.com (attempt {attempt}) …", flush=True)
            bundle = mvp.fetch_nba(season)
            save_cached_bundle(season, bundle)
            return slim_bundle(bundle)
        except Exception as exc:
            last_err = exc
            print(f"    failed: {exc}", flush=True)
            time.sleep(1.2 * attempt)
    raise RuntimeError(f"Could not load {season} from NBA.com: {last_err}")


def official_mvp_path() -> Path:
    return CACHE_DIR / "official-mvps.json"


def parse_bref_mvp_html(html: str) -> list[dict]:
    match = re.search(r'(<table[^>]*id="mvp_NBA".*?</table>)', html, re.S | re.I)
    if not match:
        raise RuntimeError("Basketball-Reference MVP table (id=mvp_NBA) not found")
    table = match.group(1)
    rows = re.findall(r"<tr[^>]*>(.*?)</tr>", table, re.S)
    records = []
    for row in rows:
        def cell(stat: str) -> str | None:
            m = re.search(
                rf'<t[dh][^>]*data-stat="{re.escape(stat)}"[^>]*>(.*?)</t[dh]>',
                row,
                re.S,
            )
            if not m:
                return None
            inner = re.sub(r"<br\s*/?>", " ", m.group(1))
            text = re.sub(r"<[^>]+>", "", inner)
            return unescape(re.sub(r"\s+", " ", text)).strip()

        season = cell("season")
        player = cell("player")
        team = cell("team_id") or cell("team") or ""
        if not season or not player or not re.match(r"^\d{4}-\d{2}$", season):
            continue
        records.append({"season": season, "player": player, "team": team})
    if not records:
        raise RuntimeError("No official MVP rows parsed from Basketball-Reference")
    return records


def load_official_mvps(refresh: bool) -> tuple[dict[str, dict], dict]:
    path = official_mvp_path()
    records = None
    meta = {
        "source": "Basketball-Reference",
        "source_url": OFFICIAL_MVP_URL,
    }
    if not refresh and path.exists():
        payload = json.loads(path.read_text(encoding="utf-8"))
        records = payload.get("winners")
        meta["source"] = payload.get("source") or meta["source"]
        meta["source_url"] = payload.get("source_url") or meta["source_url"]
        print(f"Using cached official MVP list ({len(records or [])} winners)", flush=True)
    if not records:
        print(f"Fetching official MVP winners from {OFFICIAL_MVP_URL} …", flush=True)
        req = urllib.request.Request(
            OFFICIAL_MVP_URL,
            headers={
                "User-Agent": mvp.NBA_HEADERS["User-Agent"],
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "en-US,en;q=0.9",
            },
        )
        with urllib.request.urlopen(req, timeout=20) as resp:
            html = resp.read().decode("utf-8", "replace")
        records = parse_bref_mvp_html(html)
        CACHE_DIR.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps({"source": meta["source"], "source_url": meta["source_url"], "winners": records}, indent=2, ensure_ascii=False)
            + "\n",
            encoding="utf-8",
        )
    by_season = {r["season"]: r for r in records}
    return by_season, meta


def names_match(a: str, b: str) -> bool:
    return mvp.fold_name(a) == mvp.fold_name(b) and bool(mvp.fold_name(a))


def score_season(bundle: dict) -> dict:
    coverage = plus_minus_coverage(bundle)
    if not coverage["present"] or coverage["missing"]:
        raise RuntimeError(
            f"{bundle['season']} is missing plus-minus "
            f"({coverage['missing']}/{coverage['total']} blank; present={coverage['present']})"
        )
    players_raw, teams = mvp.normalize_nba(bundle)
    players = mvp.enrich(players_raw)
    min_gp, qualified = mvp.choose_min_gp(players)
    if len(qualified) < 10:
        raise RuntimeError(
            f"{bundle['season']}: only {len(qualified)} qualified at {min_gp}+ GP / {mvp.MIN_MPG:.0f}+ MPG"
        )
    use_plus = all(p.get("has_plus_minus") for p in qualified) and any(
        p.get("plus_minus") for p in qualified
    )
    if not use_plus:
        raise RuntimeError(f"{bundle['season']}: plus-minus not usable after normalize")
    mvp.score_players(qualified, use_plus_minus=True)
    ranked = sorted(qualified, key=lambda p: (-p["score"], p["name"]))
    leader = ranked[0]
    team_gps = [t["gp"] for t in teams if t.get("gp")]
    return {
        "season": bundle["season"],
        "leader": leader["name"],
        "team": leader["team"],
        "team_name": leader["team_name"],
        "score": leader["score"],
        "gp": leader["gp"],
        "min": leader["min"],
        "mpg": leader["mpg"],
        "pts_pg": leader["pts_pg"],
        "reb_pg": leader["reb_pg"],
        "ast_pg": leader["ast_pg"],
        "qualified_players": len(qualified),
        "min_gp": min_gp,
        "team_gp_min": min(team_gps) if team_gps else None,
        "team_gp_max": max(team_gps) if team_gps else None,
        "plus_minus_included": True,
        "source": bundle["source"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build historical MVP Score leaders.")
    parser.add_argument("--refresh", action="store_true", help="Re-fetch NBA.com and official MVP list.")
    parser.add_argument(
        "--current-season",
        default=None,
        help="Current (in-progress) season label, e.g. 2026-27. History stops the year before.",
    )
    args = parser.parse_args(argv)

    current = args.current_season or mvp.season_candidates()[0]
    seasons = previous_completed_seasons(current)
    print(
        f"Computing historical leaders for {len(seasons)} seasons "
        f"({seasons[-1]} through {seasons[0]}); current season {current} is excluded.",
        flush=True,
    )

    official, official_meta = load_official_mvps(refresh=args.refresh)

    rows = []
    for i, season in enumerate(seasons):
        try:
            bundle = load_or_fetch_bundle(season, refresh=args.refresh)
            rec = score_season(bundle)
        except Exception as exc:
            print(f"STOP: {exc}", flush=True)
            if rows:
                print(
                    "Already finished "
                    + ", ".join(r["season"] for r in rows)
                    + ". History will not include this or earlier seasons.",
                    flush=True,
                )
            return 1
        official_row = official.get(season)
        if not official_row:
            print(f"STOP: no official MVP found for {season} on Basketball-Reference", flush=True)
            return 1
        rec["actual_mvp"] = official_row["player"]
        rec["actual_mvp_team"] = official_row.get("team") or ""
        rec["matches_actual"] = names_match(rec["leader"], rec["actual_mvp"])
        rows.append(rec)
        mark = "MATCH" if rec["matches_actual"] else "diff"
        print(
            f"  {season}: {rec['leader']} ({rec['team']}) {rec['score']:+.3f}  "
            f"actual={rec['actual_mvp']}  [{mark}]  "
            f"qualified={rec['qualified_players']}",
            flush=True,
        )
        if i + 1 < len(seasons) and not cache_path(seasons[i + 1]).exists():
            time.sleep(0.45)

    matches = sum(1 for r in rows if r["matches_actual"])
    fetched_at = mvp.now_ct()
    payload = {
        "generated_at": fetched_at.isoformat(),
        "timezone": "America/Chicago",
        "current_season": current,
        "first_season": rows[-1]["season"] if rows else FIRST_FULL_SEASON,
        "last_season": rows[0]["season"] if rows else None,
        "season_count": len(rows),
        "matches_actual": matches,
        "source": "stats.nba.com",
        "source_label": (
            "NBA.com Stats API (stats.nba.com leaguedashplayerstats + "
            "leaguedashteamstats, Regular Season totals)"
        ),
        "source_url": "https://www.nba.com/stats",
        "actual_mvp_source": official_meta["source"],
        "actual_mvp_source_url": official_meta["source_url"],
        "filter": {
            "min_gp": mvp.DEFAULT_MIN_GP,
            "min_mpg": mvp.MIN_MPG,
            "description": (
                f"Same qualification as the current tracker: at least {mvp.DEFAULT_MIN_GP} games "
                f"and at least {mvp.MIN_MPG:.0f} minutes per game. Z-scores are computed among "
                "that season's qualified players."
            ),
        },
        "formula": {
            "weights": mvp.WEIGHTS,
            "description": (
                "Among qualified players, each component is converted to a z-score "
                "(standard deviations from the qualified-player mean). Those z-scores "
                "are combined with even weights of 0.10 each (turnovers are −0.10 "
                "because lower is better). True shooting percentage is "
                "PTS / [2 × (FGA + 0.44 × FTA)]. Team win% is the player's current "
                "team's official regular-season winning percentage. Player plus-minus "
                "is the season total from NBA.com, divided by minutes. Games played is "
                "used only for the qualification filter, not the score."
            ),
        },
        "notes": (
            f"History starts in {FIRST_FULL_SEASON} because that is the first season "
            "NBA.com's leaguedashplayerstats (and leaguedashteamstats) include official "
            "plus-minus and the other box-score inputs used in this score for every player. "
            "Earlier seasons are omitted rather than scored with a partial formula. "
            "The in-progress season is listed on the live MVP Race table, not here."
        ),
        "seasons": rows,
    }
    HISTORY_PATH.parent.mkdir(parents=True, exist_ok=True)
    HISTORY_PATH.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"\nWrote {HISTORY_PATH}  ({len(rows)} seasons, {matches} matched the official MVP)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
