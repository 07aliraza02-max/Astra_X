"""ASTRA-X: Explore. Understand. Protect.   (single-file edition)

One scientific engine, two experiences (Public Space Explorer, Research Lab), plus an "AI Staff" screen in the
Research Lab: five assistants (duty analyst, GIS analyst, risk monitor, public information officer, exercise
designer) whose numbers come only from tools, whose output is a DRAFT until a named person approves it, and
whose every step is written to a tamper-evident audit log. Works without an API key (built-in offline engine).

Install:  pip install streamlit plotly pandas numpy requests reportlab folium streamlit-folium
          pip install anthropic      # optional, only for the live AI link
Run:      streamlit run astra_x.py
Other:    python astra_x.py test | monitor | assets | config      (see: python astra_x.py)

Contents
  1. Main app (public portal + research console)           unchanged from astra_x_2_.py
  2. AI Staff: shared constants, physics (phys_*), Sentry risk rules, HTTP client, number check, audit log,
     tools, agents, offline agents, components (mc_*), branding, UI helpers, monitor, AI Staff page
  3. Command line: self-tests, daily monitor, asset export
"""
import math
import os
import datetime
import requests
import numpy as np
import pandas as pd
import re
import io
import inspect
import json
from reportlab.graphics.charts.barcharts import HorizontalBarChart
from reportlab.graphics.shapes import Drawing
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import getSampleStyleSheet
from reportlab.platypus import Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle
from html import escape
import plotly.graph_objects as go
import streamlit as st
import folium
import streamlit.components.v1 as components

# --- extra imports for the AI Staff part ---
import argparse
import base64
import datetime as dt
import hashlib
import random
import smtplib
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from dataclasses import dataclass, field
from email.message import EmailMessage
from pathlib import Path



def _in_streamlit():
    """True when running under `streamlit run` (or AppTest); False for plain `python astra_x.py ...`."""
    try:
        from streamlit.runtime.scriptrunner import get_script_run_ctx
        return get_script_run_ctx() is not None
    except Exception:                                                    # noqa: BLE001
        return False


IN_STREAMLIT = _in_streamlit()
if IN_STREAMLIT:
    st.set_page_config(page_title="ASTRA-X", page_icon="🪐", layout="wide")


def wide(fn):
    """Full-width keyword that works on both old (use_container_width) and new (width) Streamlit."""
    try:
        params = inspect.signature(fn).parameters
    except (TypeError, ValueError):
        return {}
    if "width" in params:
        return {"width": "stretch"}
    if "use_container_width" in params:
        return {"use_container_width": True}
    return {}

TNT_J_PER_MT = 4.184e15
HIROSHIMA_MT = 0.015
TSAR_BOMBA_MT = 50
K_TOTAL, K_HEAVY, K_LIGHT = 2.5, 6.0, 15.0
DEATH_RATE = {"Total destruction": 0.90, "Heavy damage": 0.50, "Light damage": 0.05}
ZONES = list(DEATH_RATE)

SHIP_MASS = 570
SHIP_SPEED = 6100
BETA = 3.6
EARTH_RADIUS = 6.4e6
SECONDS_PER_YEAR = 3.156e7
G = 6.674e-11
TRACTOR_MASS = 20_000
NUKE_MT = 1.0
COUPLING = 0.01
EJECTA_SPEED = 1000
SOUND_SPEED_KMS = 0.343

CITIES = {
    "New Delhi": (28.6139, 77.2090, 16_800_000, 11_300),
    "Mumbai": (19.0760, 72.8777, 12_500_000, 20_700),
    "New York": (40.7128, -74.0060, 8_300_000, 11_000),
    "London": (51.5074, -0.1278, 9_000_000, 5_700),
    "Tokyo": (35.6762, 139.6503, 9_700_000, 15_600),
    "Paris": (48.8566, 2.3522, 2_100_000, 20_600),
    "Sydney": (-33.8688, 151.2093, 5_300_000, 2_000),
}

PRESETS = {
    "Apophis (hypothetical hit)": (340, 12.6, 45, 3200),
    "Bennu (hypothetical hit)": (490, 12.7, 45, 1190),
    "Tunguska 1908 (medium)": (50, 15.0, 45, 2500),
    "Chelyabinsk 2013 (small)": (20, 19.0, 18, 3300),
    "Dinosaur killer (huge)": (10000, 20.0, 60, 3000),
    "Custom": (100, 20.0, 45, 3000),
}


def simulate(diameter_m, speed_kms, angle_deg, density):
    mass = density * (4 / 3) * math.pi * (diameter_m / 2) ** 3
    v = speed_kms * 1000
    energy = 0.5 * mass * v**2 
    megatons = energy / TNT_J_PER_MT
    cube_root = megatons ** (1 / 3)
    radii = {
        "Total destruction": K_TOTAL * cube_root,
        "Heavy damage": K_HEAVY * cube_root,
        "Light damage": K_LIGHT * cube_root,
    }
    airburst = diameter_m < 60 and density < 4000
    crater_km = 0.0
    if not airburst:
        crater_m = (1.161 * (density / 2500) ** (1 / 3) * diameter_m**0.78
                    * v**0.44 * 9.81**-0.22
                    * math.sin(math.radians(angle_deg)) ** (1 / 3))
        crater_km = crater_m * 1.25 / 1000
    return mass, energy, megatons, radii, crater_km, airburst


SURROUND_DENS = 300  # people per km2 outside the city proper (suburbs and villages), adjustable in Impact Physics


def people_within(r_km, pop, density, surround=SURROUND_DENS):
    """People inside radius r: the city is a uniform disc, and the land beyond it has a thin surrounding population."""
    city_radius = math.sqrt(pop / density / math.pi)
    inside = pop * min(1.0, (r_km / city_radius) ** 2)
    outside = surround * math.pi * max(0.0, r_km**2 - city_radius**2)
    return inside + outside


def casualties(radii, pop, dens, surround=SURROUND_DENS):
    total_in = people_within(radii["Total destruction"], pop, dens, surround)
    heavy_in = people_within(radii["Heavy damage"], pop, dens, surround) - total_in
    light_in = people_within(radii["Light damage"], pop, dens, surround) - total_in - heavy_in
    people = {"Total destruction": total_in, "Heavy damage": heavy_in, "Light damage": light_in}
    deaths = sum(people[z] * DEATH_RATE[z] for z in people)
    return people, deaths


def deflection(mass, years, ships):
    dv_per_ship = BETA * SHIP_MASS * SHIP_SPEED / mass
    dv_needed = EARTH_RADIUS / (years * SECONDS_PER_YEAR) if years > 0 else float("inf")
    ships_needed = math.ceil(dv_needed / dv_per_ship) if years > 0 else None
    return dv_per_ship * ships, dv_needed, ships_needed


def compare_methods(mass, diameter_m, years):
    """Rows comparing three deflection methods, or None if there is no warning time."""
    if years <= 0:
        return None
    need = EARTH_RADIUS / (years * SECONDS_PER_YEAR)
    methods = [
        ("Kinetic impactor (DART-style)", BETA * SHIP_MASS * SHIP_SPEED / mass, 200, "spacecraft"),
        ("Gravity tractor", G * TRACTOR_MASS / diameter_m**2 * years * SECONDS_PER_YEAR, 3, "tractor(s)"),
        ("Nuclear standoff blast (1 Mt)",
         2 * COUPLING * NUKE_MT * TNT_J_PER_MT / (mass * EJECTA_SPEED), 10, "device(s)"),
    ]
    rows = []
    for name, dv, limit, unit in methods:
        n = math.ceil(need / dv)
        rows.append({"method": name, "push": dv, "units": n, "unit": unit,
                     "limit": limit, "realistic": n <= limit})
    return rows


def seismic_magnitude(energy_j):
    return 0.67 * math.log10(energy_j) - 5.87


def impact_interval_text(megatons):
    if megatons >= 1e6:
        return "about once per 100 million years or rarer"
    per_year = 3.7 * (megatons * 1000) ** -0.9
    years = 1 / per_year
    if years < 1:
        return "more than once a year"
    return f"about once every {years:,.0f} years"


def run(s):
    """Run everything for a scenario dict. Used by all screens so numbers always agree."""
    mass, energy, mt, radii, crater, airburst = simulate(s["diameter"], s["speed"], s["angle"], s["density"])
    people, deaths = casualties(radii, s["pop"], s["dens"], s.get("bg", SURROUND_DENS))
    dv_fleet, dv_needed, ships_needed = deflection(mass, s["years"], s["ships"])
    return dict(s, mass=mass, energy=energy, megatons=mt, radii=radii, crater_km=crater,
                airburst=airburst, people=people, deaths=deaths, dv_fleet=dv_fleet,
                dv_needed=dv_needed, ships_needed=ships_needed, deflects=dv_fleet >= dv_needed,
                magnitude=seismic_magnitude(energy),
                blast_minutes=radii["Light damage"] / SOUND_SPEED_KMS / 60,
                interval=impact_interval_text(mt))


def crater_text(r):
    return "Airburst, no crater" if r["airburst"] else f"{r['crater_km']:,.1f} km"

SEVERITY = [("Minor", "< 1 Mt", 1), ("Moderate", "1–100", 100),
            ("High", "100–10,000", 10_000), ("Extreme", "> 10,000", math.inf)]
LIKELIHOOD = [("Negligible", "< 10⁻⁶", 1e-6), ("Very low", "10⁻⁶–10⁻⁴", 1e-4),
              ("Low", "10⁻⁴–10⁻²", 1e-2), ("Elevated", "> 10⁻²", math.inf)]
REFERENCE = {"diameter": 300, "speed": 17.0, "density": 3000}


def severity(megatons):
    return next(name for name, _, top in SEVERITY if megatons < top)


def likelihood(probability):
    if probability is None or probability <= 0:
        return "Not assessed"
    return next(name for name, _, top in LIKELIHOOD if probability < top)


def attribution(diameter, speed, density, ref=REFERENCE):
    """Exact log10(energy) contributions: energy is proportional to d^3 * density * v^2."""
    parts = {
        "Diameter": 3 * math.log10(diameter / ref["diameter"]),
        "Velocity": 2 * math.log10(speed / ref["speed"]),
        "Density": math.log10(density / ref["density"]),
    }
    parts["Total vs reference"] = sum(parts.values())
    return parts


def energy_mt(diameter, speed, angle, density):
    return simulate(diameter, speed, angle, density)[2]


def uncertainty(diameter, speed, angle, density, d_range=None):
    """d_range: (min, max) diameter in m from NASA when known, else a +/-35 % brightness estimate."""
    lo_d, hi_d = d_range if d_range else (0.65 * diameter, 1.35 * diameter)
    label = "Diameter range (NASA min-max)" if d_range else "Diameter ±35 % (from brightness)"
    cases = [
        (label, (lo_d, density), (hi_d, density)),
        ("Density 1,300–7,800 (unmeasured)", (diameter, 1300), (diameter, 7800)),
        ("Both at their extremes", (lo_d, 1300), (hi_d, 7800)),
    ]
    out = []
    for label, (d1, r1), (d2, r2) in cases:
        lo, hi = energy_mt(d1, speed, angle, r1), energy_mt(d2, speed, angle, r2)
        out.append({"label": label, "low": lo, "high": hi,
                    "bands": (severity(lo), severity(hi))})
    return out


def explain(diameter, speed, angle, density, probability):
    mt = energy_mt(diameter, speed, angle, density)
    parts = attribution(diameter, speed, density)
    main = max(("Diameter", "Velocity", "Density"), key=lambda k: abs(parts[k]))
    factors = ", ".join(f"{k.lower()} ×{10 ** parts[k]:.2f}" for k in ("Diameter", "Velocity", "Density"))
    like = likelihood(probability)
    text = (f"The severity rating is {severity(mt)} ({mt:,.0f} Mt). Compared with a 300 m, 17 km/s, "
            f"3,000 kg/m³ reference at the same angle, the factors are: {factors}. "
            f"{main} has the largest effect. ")
    if like == "Not assessed":
        return text + "Collision likelihood is not assessed because no impact probability is available."
    return text + f"Collision likelihood is rated separately as {like} (probability {probability:.1e})."


# ============================================================================
# NASA NeoWs feed
# ============================================================================
URL = "https://api.nasa.gov/neo/rest/v1/feed"


def parse_feed(payload):
    found = []
    for day in payload["near_earth_objects"].values():
        for neo in day:
            m = neo["estimated_diameter"]["meters"]
            diameter = (m["estimated_diameter_min"] + m["estimated_diameter_max"]) / 2
            approach = neo["close_approach_data"][0]
            v_rel = float(approach["relative_velocity"]["kilometers_per_second"])
            found.append({
                "name": neo["name"],
                "dmin": max(1, round(m["estimated_diameter_min"])),
                "dmax": max(1, round(m["estimated_diameter_max"])),
                "h": neo.get("absolute_magnitude_h"),
                "is_sentry": bool(neo.get("is_sentry_object")),
                "diameter": max(1, round(diameter)),
                "v_rel": v_rel,
                "v_hit": min(72.0, round(math.sqrt(v_rel**2 + 11.2**2), 1)),
                "miss_ld": float(approach["miss_distance"]["lunar"]),
                "miss_km": float(approach["miss_distance"]["kilometers"]),
                "date": approach["close_approach_date"],
                "hazardous": bool(neo["is_potentially_hazardous_asteroid"]),
            })
    return found


def date_windows(start, days):
    """Split a range into windows of at most 7 days (the API limit)."""
    out = []
    for offset in range(0, days, 7):
        first = start + datetime.timedelta(days=offset)
        out.append((first, first + datetime.timedelta(days=min(7, days - offset) - 1)))
    return out


def fetch(days=1, api_key="DEMO_KEY"):
    found = []
    for first, last in date_windows(datetime.date.today(), days):
        r = requests.get(URL, params={"start_date": first.isoformat(), "end_date": last.isoformat(),
                                      "api_key": api_key}, timeout=15)
        r.raise_for_status()
        found += parse_feed(r.json())
    return sorted(found, key=lambda a: a["diameter"], reverse=True)

HEADERS = {"User-Agent": "ASTRA-X/1.0 (educational app)"}
SSD = "https://ssd-api.jpl.nasa.gov"
EARTH_ESCAPE = 11.2  # km/s


@st.cache_data(ttl=3600, show_spinner=False)
def _get(url, params=()):
    """GET a JSON document. params is a tuple of pairs so the call can be cached."""
    r = requests.get(url, params=dict(params), headers=HEADERS, timeout=25)
    if r.status_code == 429 or r.status_code >= 500:
        r.raise_for_status()
    try:
        return r.json()
    except ValueError:
        r.raise_for_status()
        raise


def _num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def impact_speed(v_inf):
    """Speed at the top of the atmosphere from the speed at infinity (adds Earth's pull)."""
    return min(72.0, round(math.sqrt(v_inf**2 + EARTH_ESCAPE**2), 1))


def diameter_from_h(h, albedo=0.14):
    """Standard relation D(km) = 1329 / sqrt(albedo) * 10^(-H/5)."""
    return round(1329 / math.sqrt(albedo) * 10 ** (-h / 5) * 1000)


def parse_sentry_list(payload):
    """All objects JPL Sentry currently tracks, riskiest (cumulative Palermo) first."""
    out = []
    for o in payload.get("data", []):
        d_km, h = _num(o.get("diameter")), _num(o.get("h"))
        out.append(dict(
            des=str(o.get("des", "")).strip(), name=str(o.get("fullname", o.get("des", ""))).strip(),
            ip=_num(o.get("ip")), ps_cum=_num(o.get("ps_cum")), ps_max=_num(o.get("ps_max")),
            ts_max=_num(o.get("ts_max")), h=h, v_inf=_num(o.get("v_inf")), years=o.get("range"),
            n_imp=int(_num(o.get("n_imp")) or 0),
            diameter=round(d_km * 1000) if d_km else (diameter_from_h(h) if h is not None else None),
            diameter_src="JPL Sentry" if d_km else "estimated from H (albedo 0.14 assumed)"))
    return sorted(out, key=lambda o: -(o["ps_cum"] if o["ps_cum"] is not None else -99))


def parse_sentry_object(payload):
    s = payload.get("summary")
    if not s:
        return None
    d_km = _num(s.get("diameter"))
    return dict(name=s.get("fullname"), ip=_num(s.get("ip")), ps_cum=_num(s.get("ps_cum")),
                ps_max=_num(s.get("ps_max")), ts_max=_num(s.get("ts_max")),
                diameter=round(d_km * 1000) if d_km else None, v_imp=_num(s.get("v_imp")),
                energy_mt=_num(s.get("energy")), mass=_num(s.get("mass")), n_imp=int(_num(s.get("n_imp")) or 0))


def parse_cad(payload):
    fields, rows = payload.get("fields") or [], payload.get("data") or []
    return [dict(zip(fields, row)) for row in rows]


def parse_sbdb(payload):
    """Return None if unknown, {'ambiguous': [...]} if several match, else a flat dict."""
    if payload.get("list"):
        return {"ambiguous": [str(x.get("name") or x.get("pdes")) for x in payload["list"][:8]]}
    obj = payload.get("object")
    if not obj:
        return None
    phys = {p.get("name"): p.get("value") for p in payload.get("phys_par", [])}
    extent = [float(x) for x in re.findall(r"\d+(?:\.\d+)?", str(phys.get("extent") or ""))]
    extent = sorted(extent, reverse=True)
    if len(extent) == 2:
        extent.append(extent[1])
    density = _num(phys.get("density"))
    return dict(name=obj.get("fullname", "").strip(), des=obj.get("des"), pha=bool(obj.get("pha")),
                neo=bool(obj.get("neo")), orbit_class=(obj.get("orbit_class") or {}).get("name"),
                h=_num(phys.get("H")), diameter_km=_num(phys.get("diameter")), albedo=_num(phys.get("albedo")),
                rot_per=_num(phys.get("rot_per")), density=density * 1000 if density else None,
                taxonomy=(phys.get("spec_T") or phys.get("spec_B")), extent=extent[:3] if len(extent) >= 3 else None)


TAXON_DENSITY = {"C": 1400, "B": 1400, "F": 1400, "G": 1400, "P": 1300, "D": 1300, "T": 1800,
                 "S": 2700, "Q": 2700, "A": 2700, "L": 2700, "K": 2700, "V": 3000, "E": 2500, "X": 2500, "M": 4000}


def taxonomy_density(tax):
    return TAXON_DENSITY.get(str(tax or "").strip().upper()[:1])


def load_asteroid(query, fallback_speed=20.0):
    """Look an asteroid up in JPL SBDB, CAD and Sentry. Every value carries its source."""
    sb = parse_sbdb(_get(SSD + "/sbdb.api", (("sstr", query), ("phys-par", "1"))))
    if sb is None:
        raise LookupError(f"JPL does not know an object called '{query}'.")
    if "ambiguous" in sb:
        raise LookupError("Several objects match: " + "; ".join(sb["ambiguous"]) + ". Be more specific.")
    des = sb["des"]
    try:
        sentry = parse_sentry_object(_get(SSD + "/sentry.api", (("des", des),)))
    except Exception:
        sentry = None
    try:
        cad = parse_cad(_get(SSD + "/cad.api", (("des", des), ("date-min", "now"), ("date-max", "2200-12-31"),
                                                ("dist-max", "0.5"), ("sort", "date"), ("limit", "1"))))
    except Exception:
        cad = []
    if sb["diameter_km"]:
        diameter, dsrc = round(sb["diameter_km"] * 1000), "JPL SBDB"
    elif sb["h"] is not None:
        diameter, dsrc = diameter_from_h(sb["h"], sb["albedo"] or 0.14), \
            f"estimated from H (albedo {sb['albedo'] or 0.14} {'measured' if sb['albedo'] else 'assumed'})"
    elif sentry and sentry["diameter"]:
        diameter, dsrc = sentry["diameter"], "JPL Sentry"
    else:
        raise LookupError(f"{sb['name']} has no size information (no diameter and no H).")
    if sb["density"]:
        density, rsrc = round(sb["density"]), "measured (JPL SBDB)"
    elif taxonomy_density(sb["taxonomy"]):
        density, rsrc = taxonomy_density(sb["taxonomy"]), f"typical for taxonomy class {sb['taxonomy']}"
    else:
        density, rsrc = 3000, "assumed: no density or taxonomy known"
    if cad and _num(cad[0].get("v_inf")):
        speed, ssrc = impact_speed(float(cad[0]["v_inf"])), \
            f"JPL CAD: v_inf {float(cad[0]['v_inf']):.1f} km/s at the {cad[0].get('cd', '')[:10]} approach"
    elif sentry and sentry["v_imp"]:
        speed, ssrc = round(sentry["v_imp"], 1), "JPL Sentry impact speed"
    else:
        speed, ssrc = fallback_speed, "kept from your previous setting: no approach data found"
    return dict(sb, name=sb["name"], diameter=int(diameter), diameter_src=dsrc, density=int(min(8000, max(500, density))), density_src=rsrc,
                speed=min(72.0, max(11.0, float(speed))), speed_src=ssrc,
                probability=sentry["ip"] if sentry else None, ps_cum=sentry["ps_cum"] if sentry else None,
                ts_max=sentry["ts_max"] if sentry else None, on_sentry=bool(sentry))


def match_sentry(name, by_des):
    """Match a NeoWs name such as '99942 Apophis (2004 MN4)' or '(2010 RF12)' to a Sentry designation."""
    n = str(name).strip()
    cands = [n.strip("()").strip()]
    m = re.match(r"^(\d+)\s", n)
    if m:
        cands.append(m.group(1))
    m = re.search(r"\(([^)]+)\)\s*$", n)
    if m:
        cands.append(m.group(1).strip())
    return next((by_des[c] for c in cands if c in by_des), None)


def geojson_area_km2(geom):
    """Area of a GeoJSON Polygon or MultiPolygon with a local flat-earth projection (fine at city scale)."""
    def ring(coords):
        lat0 = sum(p[1] for p in coords) / len(coords)
        kx, ky = 111.320 * math.cos(math.radians(lat0)), 110.574
        pts = [(p[0] * kx, p[1] * ky) for p in coords]
        return abs(sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]))) / 2

    def polygon(rings):
        return ring(rings[0]) - sum(ring(h) for h in rings[1:])
    kind = (geom or {}).get("type")
    if kind == "Polygon":
        return polygon(geom["coordinates"])
    if kind == "MultiPolygon":
        return sum(polygon(p) for p in geom["coordinates"])
    return None


def search_places(query):
    data = _get("https://geocoding-api.open-meteo.com/v1/search",
                (("name", query), ("count", "6"), ("language", "en"), ("format", "json")))
    return [dict(label=", ".join(str(p[k]) for k in ("name", "admin1", "country") if p.get(k)),
                 lat=p["latitude"], lon=p["longitude"], pop=p.get("population"))
            for p in data.get("results", [])]


def place_density(lat, lon):
    """People per km2 needs an area: take the city boundary from OpenStreetMap. Returns (area_km2 or None)."""
    data = _get("https://nominatim.openstreetmap.org/reverse",
                (("lat", str(lat)), ("lon", str(lon)), ("zoom", "10"), ("format", "jsonv2"),
                 ("polygon_geojson", "1")))
    return geojson_area_km2(data.get("geojson"))


def sentry_sorted():
    return parse_sentry_list(_get(SSD + "/sentry.api"))


RANGES = {"Carbonaceous": (1100, 2200), "Silicate": (2000, 3500),
          "Stony-iron": (4000, 6000), "Metallic": (5000, 7800)}
MATERIAL = {"Carbonaceous": "Rocky, hydrated minerals", "Silicate": "Stony silicate rock",
            "Metallic": "Iron-nickel metal", "Stony-iron": "Mixed rock and metal",
            "Mixed composition": "Heterogeneous"}
LAB_CHOICES = {"Carbonaceous": 1300, "Silicate": 2700, "Metallic": 7800}


def density_scores(density):
    """Heuristic class share from bulk density alone. Not a trained model."""
    raw = {}
    for name, (lo, hi) in RANGES.items():
        z = (density - (lo + hi) / 2) / ((hi - lo) / 2)
        raw[name] = math.exp(-0.5 * z * z)
    total = sum(raw.values())
    if total < 1e-12:
        return {name: 0.25 for name in RANGES}
    return dict(sorted(((k, v / total) for k, v in raw.items()), key=lambda kv: -kv[1]))


def behaviour(diameter, speed, angle, cases):
    """cases: list of (label, density)."""
    rows = []
    for label, density in cases:
        mass, _, mt, radii, crater, airburst = simulate(diameter, speed, angle, density)
        rows.append({"label": label, "density": density, "mass": mass, "megatons": mt,
                     "crater_km": crater, "airburst": airburst, "radii": radii})
    return rows


def prepare(df):
    """Validate, sort and normalise to 1.0 at 0.55 um. Raises ValueError with a readable message."""
    df = df.rename(columns={c: str(c).strip().lower() for c in df.columns})
    if not {"wavelength_um", "reflectance"} <= set(df.columns):
        raise ValueError("The CSV needs the columns wavelength_um and reflectance.")
    df = df[["wavelength_um", "reflectance"]].apply(pd.to_numeric, errors="coerce").dropna()
    df = df.drop_duplicates("wavelength_um").sort_values("wavelength_um").reset_index(drop=True)
    if len(df) < 5:
        raise ValueError("At least 5 numeric data points are needed.")
    w = df["wavelength_um"].to_numpy()
    if w[0] > 0.55 or w[-1] < 0.55:
        raise ValueError("The spectrum must cover 0.55 µm (used for normalisation). Check the units are µm.")
    norm = float(np.interp(0.55, w, df["reflectance"].to_numpy()))
    if norm <= 0:
        raise ValueError("Reflectance at 0.55 µm must be positive.")
    df["reflectance"] = df["reflectance"] / norm
    return df


def parse_templates(df):
    """Optional reference templates: a wavelength_um column plus one column per class (e.g. Bus-DeMeo)."""
    df = df.rename(columns={c: str(c).strip() for c in df.columns})
    wcol = next((c for c in df.columns if c.lower() == "wavelength_um"), None)
    if wcol is None:
        raise ValueError("The template CSV needs a wavelength_um column plus one column per class.")
    out = {}
    for col in df.columns:
        if col == wcol:
            continue
        sub = df[[wcol, col]].apply(pd.to_numeric, errors="coerce").dropna().sort_values(wcol)
        if len(sub) < 5:
            continue
        w, y = sub[wcol].to_numpy(), sub[col].to_numpy()
        if w[0] <= 0.55 <= w[-1] and np.interp(0.55, w, y) > 0:
            y = y / np.interp(0.55, w, y)
        out[col] = (w, y)
    if not out:
        raise ValueError("No usable class columns found in the template CSV.")
    return out


def similarity(df, refs):
    """0..1 score per reference: exp(-RMS difference / 0.12) over the overlapping range."""
    w, r = df["wavelength_um"].to_numpy(), df["reflectance"].to_numpy()
    scores = {}
    for name, (x, y) in refs.items():
        mask = (w >= x[0]) & (w <= x[-1])
        if mask.any():
            rms = float(np.sqrt(np.mean((r[mask] - np.interp(w[mask], x, y)) ** 2)))
            scores[name] = float(np.exp(-rms / 0.12))
    return dict(sorted(scores.items(), key=lambda kv: -kv[1]))


def band_depth(df, left, centre, right):
    """Depth below a straight continuum between two shoulders, or None if not covered."""
    w, r = df["wavelength_um"].to_numpy(), df["reflectance"].to_numpy()
    if w[0] > left or w[-1] < right:
        return None
    rl, rc, rr = np.interp([left, centre, right], w, r)
    continuum = rl + (rr - rl) * (centre - left) / (right - left)
    return float(1 - rc / continuum)


def _band(df, left, right, lo, hi):
    """Continuum-removed band between two shoulders: (centre um, depth, area) or None if not covered."""
    w, r = df["wavelength_um"].to_numpy(), df["reflectance"].to_numpy()
    if w[0] > left or w[-1] < right:
        return None
    g = np.linspace(left, right, 240)
    y = np.interp(g, w, r)
    c = y / (y[0] + (y[-1] - y[0]) * (g - left) / (right - left))
    i = int(np.argmin(np.where((g >= lo) & (g <= hi), c, np.inf)))
    dep = 1 - c
    area = float(np.sum((dep[:-1] + dep[1:]) / 2 * np.diff(g)))
    return float(g[i]), float(1 - c[i]), area


def band_metrics(df):
    """Band I (about 1 um) and Band II (about 2 um) centre, depth, area, band-area ratio and slope."""
    m = {}
    b1, b2 = _band(df, 0.75, 1.30, 0.80, 1.20), _band(df, 1.50, 2.45, 1.80, 2.20)
    if b1:
        m["band1_center"], m["band1_depth"], m["band1_area"] = b1
    if b2:
        m["band2_center"], m["band2_depth"], m["band2_area"] = b2
    if b1 and b2 and b1[2] > 1e-6:
        m["bar"] = b2[2] / b1[2]
    w, r = df["wavelength_um"].to_numpy(), df["reflectance"].to_numpy()
    top = min(2.40, float(w[-1]))
    if w[0] <= 0.75 and top - 0.75 >= 1.0:
        r0, r1 = np.interp([0.75, top], w, r)
        m["slope"], m["slope_range"] = float((r1 - r0) / r0 / (top - 0.75)), f"0.75–{top:.2f} µm"
    return m


def classify(m):
    """Rule-of-thumb class indicator from band parameters (Gaffey-style). Not a Bus-DeMeo classification."""
    d1, c1, bar, slope = m.get("band1_depth"), m.get("band1_center"), m.get("bar"), m.get("slope")
    if d1 is None:
        return "Not classifiable", "The 0.75–1.30 µm range is not covered."
    if d1 < 0.03:
        if slope is None:
            return "Featureless", "No 1 µm band; spectral slope not measurable."
        if slope < 0.10:
            return "Featureless, neutral (C / B / X-complex-like)", f"No 1 µm band, slope {slope:.2f} per µm."
        if slope < 0.40:
            return "Featureless, moderately red (X / T / P-like)", f"No 1 µm band, slope {slope:.2f} per µm."
        return "Featureless, very red (D-like)", f"No 1 µm band, slope {slope:.2f} per µm."
    if d1 > 0.25 and c1 < 0.95 and bar is not None and bar > 1.3:
        return "V-like (pyroxene-rich, basaltic)", f"Deep band at {c1:.2f} µm, band-area ratio {bar:.2f}."
    if c1 >= 1.04 and (bar is None or bar < 0.2):
        return "A-like (olivine-rich)", f"Band centre {c1:.2f} µm with a weak or absent 2 µm band."
    if 0.90 <= c1 < 1.05:
        return "S-like (olivine–pyroxene mix)", \
            f"Band centre {c1:.2f} µm" + (f", band-area ratio {bar:.2f}." if bar is not None else ", 2 µm band not covered.")
    return "Band-bearing, unclassified", f"1 µm band at {c1:.2f} µm, depth {d1:.0%}."


def features(df):
    out = []
    for label, args, threshold in [("0.7 µm", (0.55, 0.70, 0.85), 0.01),
                                   ("1 µm", (0.75, 0.95, 1.40), 0.05),
                                   ("2 µm", (1.60, 2.00, 2.40), 0.03)]:
        depth = band_depth(df, *args)
        if depth is None:
            out.append(f"{label}: not covered by this spectrum")
        else:
            strength = "absorption detected" if depth > threshold else "no clear band"
            out.append(f"{label}: {strength} (depth {max(depth, 0):.1%})")
    return out


# ============================================================================
# Assistant
# ============================================================================
SUGGESTED = [
    "Explain the simulation results in simple language.",
    "What happens if a 500-meter asteroid hits Earth?",
    "Which asteroid has the highest calculated impact risk?",
    "Why is this asteroid considered dangerous?",
    "Iron versus carbonaceous asteroids: what differs?",
    "Can we stop it?",
]


def context_text(r):
    return (f"Asteroid: {r['name']}; target: {r['city']}; diameter {r['diameter']} m; speed {r['speed']} km/s; "
            f"angle {r['angle']} deg; density {r['density']} kg/m3; mass {r['mass']:.3e} kg; "
            f"energy {r['megatons']:,.2f} Mt; crater {crater_text(r)}; "
            + "; ".join(f"{z} radius {r['radii'][z]:.1f} km" for z in ZONES)
            + f"; estimated deaths {r['deaths']:,.0f}; years of warning {r['years']}; "
            f"spacecraft {r['ships']}; spacecraft needed {r['ships_needed']}; severity {severity(r['megatons'])}; "
            + (f"impact probability {r['probability']:.2e} (JPL Sentry). " if r.get("probability")
               else "impact probability: not assessed (hypothetical scenario or not on JPL Sentry). ")
            + "Assumptions: uniform city, fatality rates 90/50/5 %.")


def _summary(r):
    return (f"A {r['diameter']:,} m asteroid hitting at {r['speed']} km/s carries about **{r['megatons']:,.1f} Mt** "
            f"of TNT energy ({r['megatons'] / HIROSHIMA_MT:,.0f} Hiroshima bombs). "
            + ("It would explode in the air without a crater. " if r["airburst"]
               else f"It would dig a crater about **{r['crater_km']:,.1f} km** wide. ")
            + f"Total destruction reaches {r['radii']['Total destruction']:,.1f} km, heavy damage "
            f"{r['radii']['Heavy damage']:,.1f} km and light damage {r['radii']['Light damage']:,.1f} km. "
            f"For {r['city']} the estimate is **{r['deaths']:,.0f} deaths**.\n\n"
            "_Rough estimate: the 90 / 50 / 5 % fatality rates and a uniform city plus thin surroundings are assumptions._")


def answer(question, r, catalogue, sentry=None):
    """Return (answer markdown, grounding label). catalogue: dicts with name/diameter/speed; sentry: live list."""
    q = question.lower()
    size = re.search(r"(\d+(?:\.\d+)?)\s*-?\s*(km|kilomet\w*|m\b|met\w*)", q)

    if re.search(r"\b(iron|metal\w*)\b", q) or any(w in q for w in ("carbon", "composition", "silicate", "density")):
        rows = behaviour(r["diameter"], r["speed"], r["angle"], list(LAB_CHOICES.items()))
        table = "| Composition | Density | Energy | Crater |\n|---|---|---|---|\n" + "".join(
            f"| {x['label']} | {x['density']:,} kg/m³ | {x['megatons']:,.1f} Mt | "
            f"{'airburst' if x['airburst'] else format(x['crater_km'], '.1f') + ' km'} |\n" for x in rows)
        return ("Same size, speed and angle as the current scenario:\n\n" + table +
                "\nEnergy grows in proportion to density; crater width grows with its cube root. "
                "Porosity, strength and break-up are not modelled."), "composition.behaviour()"

    if any(w in q for w in ("highest", "most dangerous", "riskiest", "biggest risk", "which asteroid")):
        if sentry:
            lines = "\n".join(
                f"{i}. **{o['name']}**: probability {o['ip']:.1e} (1 in {1 / o['ip']:,.0f}), Palermo {o['ps_cum']:+.2f}, "
                f"Torino {o['ts_max']:.0f}, possible impacts {o['years']}"
                for i, o in enumerate([o for o in sentry if o["ip"] and o["ps_cum"] is not None][:5], 1))
            return ("Highest **calculated impact risk** among objects on JPL Sentry (live data, ranked by cumulative "
                    "Palermo scale):\n\n" + lines + "\n\nA Palermo value below 0 means the risk is lower than the "
                    "background risk. Torino 0 means no unusual hazard."), "JPL Sentry (live)"
        ranked = sorted(((energy_mt(a["diameter"], a["speed"], 45, 3000), a["name"]) for a in catalogue),
                        reverse=True)[:5]
        lines = "\n".join(f"{i}. **{n}**: {mt:,.0f} Mt, severity {severity(mt)}"
                          for i, (mt, n) in enumerate(ranked, 1))
        return ("JPL Sentry could not be reached, so this ranks **severity** only (energy if it hit, 45°, "
                "3,000 kg/m³):\n\n" + lines + "\n\nThis is not a ranking of collision probability."), "risk.severity()"

    if any(w in q for w in ("stop", "deflect", "defen", "spacecraft", "save", "nuclear", "tractor")):
        rows = compare_methods(r["mass"], r["diameter"], r["years"])
        if rows is None:
            return "With zero years of warning there is no time to deflect it.", "compare_methods()"
        lines = "\n".join(f"- {x['method']}: {x['units']:,} {x['unit']} "
                          f"({'realistic' if x['realistic'] else 'not realistic'})" for x in rows)
        return (f"With {r['years']} years of warning, your {r['ships']} spacecraft are "
                f"**{'enough' if r['deflects'] else 'not enough'}**.\n\n{lines}\n\n"
                "_Simplified physics, not engineering guidance._"), "deflection() · compare_methods()"

    if size and any(w in q for w in ("asteroid", "hit", "happen", "impact", "rock")):
        value = float(size.group(1)) * (1000 if size.group(2).startswith("k") else 1)
        if 1 <= value <= 20000:
            alt = run(dict(r, name=f"{value:,.0f} m asteroid", diameter=value))
            return _summary(alt), "new scenario run: simulate() · casualties()"
        return "I can simulate diameters from 1 m to 20 km.", "input check"

    if any(w in q for w in ("why", "dangerous", "risk", "severity")):
        return explain(r["diameter"], r["speed"], r["angle"], r["density"], r.get("probability")), "risk.explain()"

    if any(w in q for w in ("how often", "frequen", "earthquake", "magnitude", "blast")):
        return (f"Impacts of this energy happen **{r['interval']}**. The seismic magnitude is about "
                f"**{r['magnitude']:.1f}**, and the blast wave needs about **{r['blast_minutes']:.1f} minutes** "
                "to reach the edge of light damage."), "impact facts"

    if any(w in q for w in ("explain", "result", "summar", "simple", "happen", "death", "crater", "energy")):
        return _summary(r), "simulate() · casualties()"

    return ("I can explain the current results, simulate another size, compare compositions, rank asteroids "
            "by severity, or assess deflection. For open questions, add a Claude API key."), "built-in help"


def ask_claude(history, r, api_key, model="claude-sonnet-5-5"):
    system = ("You are the ASTRA-X assistant. Answer in simple language. Use only the numbers in this "
              "simulation context; if a value is not there, say you do not have it. Never invent an impact "
              "probability.\n\n" + context_text(r))
    res = requests.post("https://api.anthropic.com/v1/messages",
                        headers={"x-api-key": api_key, "anthropic-version": "2023-06-01"},
                        json={"model": model, "max_tokens": 1000, "system": system, "messages": history},
                        timeout=60)
    res.raise_for_status()
    return "".join(b.get("text", "") for b in res.json()["content"] if b.get("type") == "text")

SECTIONS = ["Executive summary", "Asteroid identification", "Physical properties", "Composition analysis",
            "Spectral signature analysis", "Impact simulation results", "3D visualization",
            "Multi-scenario comparison", "Explainable AI risk assessment", "Planetary defense assessment",
            "Scientific assumptions", "Limitations and references"]

ASSUMPTIONS = [
    "Impact energy = 1/2 m v^2 (full kinetic energy). The angle changes crater size (sin^(1/3)), not energy.",
    "Damage radii use cube-root blast scaling (2.5, 6 and 15 km per Mt^(1/3)).",
    "The city is a uniform disc with a thin surrounding population (default 300 people/km²); fatality rates of 90 / 50 / 5 % are assumed.",
    "Airburst (no crater) when diameter < 60 m and density < 4,000 kg/m3.",
    "Kinetic impactor: 570 kg at 6.1 km/s with momentum factor 3.6.",
]
LIMITS = [
    "Rough educational approximations, not for operational use.",
    "Porosity, material strength and fragmentation are not modelled.",
    "Impact frequency: fit to fireball data (Brown et al., 2002).",
    "Impact probabilities, Palermo and Torino values come from JPL Sentry when the object is listed.",
    "Compare with Impact Earth for an independent estimate.",
]


def _clean(text):
    """The built-in PDF fonts lack some symbols."""
    for a, b in {"→": "->", "⁻": "^-", "⁶": "6", "⁴": "4", "₁": "1", "₀": "0", "≈": "~", "−": "-", "³": "3", "²": "2"}.items():
        text = str(text).replace(a, b)
    return text


def _pdf(title, blocks):
    """blocks: list of ('h', text) | ('p', text) | ('t', rows) | ('d', drawing)."""
    buf = io.BytesIO()
    styles = getSampleStyleSheet()
    doc = SimpleDocTemplate(buf, pagesize=A4, title=_clean(title), leftMargin=44, rightMargin=44)
    story = [Paragraph("ASTRA-X", styles["Heading3"]), Paragraph(escape(_clean(title)), styles["Title"]),
             Paragraph(f"Generated {datetime.date.today():%d %b %Y} · rough educational approximations",
                       styles["Italic"]), Spacer(1, 12)]
    for kind, value in blocks:
        if kind == "h":
            story.append(Paragraph(escape(_clean(value)), styles["Heading2"]))
        elif kind == "p":
            story += [Paragraph(escape(_clean(value)), styles["BodyText"]), Spacer(1, 4)]
        elif kind == "d":
            story += [value, Spacer(1, 8)]
        else:
            data = [[Paragraph(escape(_clean(c)), styles["BodyText"]) for c in row] for row in value]
            table = Table(data, repeatRows=1, colWidths=[doc.width / len(value[0])] * len(value[0]))
            table.setStyle(TableStyle([("GRID", (0, 0), (-1, -1), 0.4, colors.lightgrey),
                                       ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#E6ECF5")),
                                       ("VALIGN", (0, 0), (-1, -1), "TOP")]))
            story += [table, Spacer(1, 8)]
    doc.build(story)
    return buf.getvalue()


def _bars(names, values):
    d = Drawing(480, 26 * len(names) + 30)
    chart = HorizontalBarChart()
    chart.x, chart.y, chart.width, chart.height = 90, 18, 370, 26 * len(names)
    chart.data = [list(values)[::-1]]
    chart.categoryAxis.categoryNames = [_clean(n) for n in names][::-1]
    chart.valueAxis.valueMin = 0
    chart.bars[0].fillColor = colors.HexColor("#1F5EFF")
    d.add(chart)
    return d


def full_report(r, sections=None, scenarios=None, spectrum=None, probability=None):
    """Sections are numbered as in SECTIONS. Each figure is labelled with its basis."""
    chosen = set(sections or SECTIONS)
    sev = severity(r["megatons"])
    blocks = []

    def head(name):
        if name in chosen:
            blocks.append(("h", f"{SECTIONS.index(name) + 1}. {name}"))
            return True
        return False

    if head("Executive summary"):
        blocks.append(("p", f"A {r['diameter']:,} m asteroid at {r['speed']} km/s would release about "
                            f"{r['megatons']:,.1f} Mt [Calculated] and cause an estimated {r['deaths']:,.0f} deaths "
                            f"[Calculated] using assumed fatality rates [Hypothetical]. Severity: {sev}."))
    if head("Asteroid identification"):
        blocks.append(("t", [["Item", "Value"], ["Name", r["name"]], ["Target", r["city"]],
                             ["Latitude, longitude", f"{r['lat']:.4f}, {r['lon']:.4f}"]]))
    if head("Physical properties"):
        blocks.append(("t", [["Property", "Value", "Basis"],
                             ["Diameter", f"{r['diameter']:,} m", "Scenario input"],
                             ["Density", f"{r['density']:,} kg/m3", "Hypothetical"],
                             ["Mass", f"{r['mass']:.2e} kg", "Calculated"],
                             ["Speed, angle", f"{r['speed']} km/s, {r['angle']} deg", "Hypothetical"]]))
    if head("Composition analysis"):
        best, share = next(iter(density_scores(r["density"]).items()))
        blocks.append(("p", f"Density alone is most consistent with the {best} class ({share:.0%} heuristic share) "
                            f"[Hypothetical]. Typical material: {MATERIAL[best]}. This is not an identification."))
    if head("Spectral signature analysis"):
        if spectrum:
            blocks.append(("p", f"Spectrum: {spectrum['source']}. Indicator: {spectrum['label']} ({spectrum['why']}) "
                                "[Calculated, rule of thumb]."))
            if spectrum["scores"]:
                blocks.append(("t", [["Template", "Similarity"]] +
                               [[k, f"{v:.2f}"] for k, v in spectrum["scores"].items()]))
        else:
            blocks.append(("p", "No spectrum analysed in this session."))
    if head("Impact simulation results"):
        blocks.append(("t", [["Result [Calculated]", "Value"], ["Energy", f"{r['megatons']:,.2f} Mt TNT"],
                             ["Crater", crater_text(r)],
                             *[[f"{z} radius", f"{r['radii'][z]:,.1f} km"] for z in ZONES],
                             ["Estimated deaths", f"{r['deaths']:,.0f}"],
                             ["Seismic magnitude", f"{r['magnitude']:.1f}"], ["Frequency", r["interval"]]]))
        blocks.append(("d", _bars(ZONES, [r["radii"][z] for z in ZONES])))
        blocks.append(("p", "Damage radius by zone (km)."))
    if head("3D visualization"):
        blocks.append(("p", "The 3D model in the app is a generic irregular shape, not a measured one. "
                            "It is not embedded in this PDF."))
    if head("Multi-scenario comparison"):
        if scenarios:
            blocks.append(("t", scenario_table(scenarios)))
        else:
            blocks.append(("p", "No scenario comparison run in this session."))
    if head("Explainable AI risk assessment"):
        blocks.append(("p", explain(r["diameter"], r["speed"], r["angle"], r["density"], probability)))
    if head("Planetary defense assessment"):
        rows = compare_methods(r["mass"], r["diameter"], r["years"])
        if rows is None:
            blocks.append(("p", "No warning time: deflection is not possible."))
        else:
            blocks.append(("p", f"{r['years']} years of warning, {r['ships']} spacecraft: "
                                f"{'deflected' if r['deflects'] else 'asteroid hits'} [Calculated]."))
            blocks.append(("t", [["Method", "Units needed", "Realistic?"]] +
                           [[x["method"], f"{x['units']:,} {x['unit']}", "Yes" if x["realistic"] else "No"]
                            for x in rows]))
    if head("Scientific assumptions"):
        blocks += [("p", f"- {a}") for a in ASSUMPTIONS]
    if head("Limitations and references"):
        blocks += [("p", f"- {a}") for a in LIMITS]
    return _pdf(f"{r['name']}: {r['city']}", blocks)


def scenario_table(results):
    """results: list of run() dicts."""
    rows = [["Quantity"] + [x["name"] for x in results]]
    for label, fn in [
        ("Diameter (m)", lambda x: f"{x['diameter']:,}"), ("Speed (km/s)", lambda x: f"{x['speed']}"),
        ("Density (kg/m3)", lambda x: f"{x['density']:,}"), ("Mass", lambda x: f"{x['mass']:.2e} kg"),
        ("Impact energy", lambda x: f"{x['megatons']:,.1f} Mt"), ("Crater", crater_text),
        ("Light-damage radius", lambda x: f"{x['radii']['Light damage']:,.1f} km"),
        ("Estimated deaths", lambda x: f"{x['deaths']:,.0f}"),
        ("Severity", lambda x: severity(x["megatons"])), ("Likelihood", lambda x: "Not assessed"),
    ]:
        rows.append([label] + [fn(x) for x in results])
    return rows


def scenario_explanation(results):
    if len(results) < 2:
        return "Add at least two scenarios to compare."
    top = max(results, key=lambda x: x["megatons"])
    low = min(results, key=lambda x: x["megatons"])
    text = (f"{top['name']} releases about {top['megatons'] / low['megatons']:,.1f} times the energy of "
            f"{low['name']}. Factors: diameter {(top['diameter'] / low['diameter']) ** 3:,.2f}x, speed "
            f"{(top['speed'] / low['speed']) ** 2:,.2f}x, density {top['density'] / low['density']:,.2f}x.")
    if sum(x["deaths"] >= 0.9 * x["pop"] * 0.999 for x in results) >= 2:
        text += (" Some scenarios put the whole city inside total destruction, so deaths stop growing. "
                 "Compare energy and radius instead.")
    return text


def scenario_pdf(results):
    names = [x["name"] for x in results]
    blocks = [("p", f"Target: {results[0]['city']}, impact angle {results[0]['angle']} degrees."),
              ("h", "Parameters and results"), ("t", scenario_table(results))]
    for title, values in [("Impact energy (Mt)", [x["megatons"] for x in results]),
                          ("Crater diameter (km)", [x["crater_km"] for x in results]),
                          ("Estimated deaths", [x["deaths"] for x in results])]:
        blocks += [("h", title), ("d", _bars(names, values))]
    blocks += [("h", "Explanation and final comparison"), ("p", scenario_explanation(results))]
    return _pdf("Scenario comparison", blocks)


def text_pdf(title, text):
    return _pdf(title, [("p", line) for line in text.split("\n") if line.strip()])


def results_json(r):
    out = dict(r)
    if out["dv_needed"] == float("inf"):
        out["dv_needed"] = None
    return json.dumps(out, indent=2)


def text_report(r):
    need = "no time" if r["ships_needed"] is None else f"{r['ships_needed']:,}"
    return f"""ASTEROID IMPACT REPORT
======================
Target: {r['city']} (lat {r['lat']:.4f}, lon {r['lon']:.4f})
Asteroid: {r['name']}
Diameter {r['diameter']:,} m | speed {r['speed']} km/s | angle {r['angle']} deg | density {r['density']:,} kg/m3
Mass: {r['mass']:.2e} kg

Energy: {r['energy']:.2e} J = {r['megatons']:,.2f} Mt TNT
Crater: {crater_text(r)}
Earthquake magnitude: about {r['magnitude']:.1f}
Frequency: {r['interval']}
Total destruction: {r['radii']['Total destruction']:,.1f} km, about {r['people']['Total destruction']:,.0f} people
Heavy damage: {r['radii']['Heavy damage']:,.1f} km, about {r['people']['Heavy damage']:,.0f} people
Light damage: {r['radii']['Light damage']:,.1f} km, about {r['people']['Light damage']:,.0f} people
Estimated deaths: {r['deaths']:,.0f}

Impact probability: {('%.2e (JPL Sentry)' % r['probability']) if r.get('probability') else 'not assessed (hypothetical or not on JPL Sentry)'}
Defense: {r['years']} years, {r['ships']} spacecraft, {need} needed
Result: {'asteroid deflected' if r['deflects'] else 'asteroid hits'}

NOTE: Rough educational approximations. Fatality rates and a uniform population are assumptions.
"""


# ============================================================================
# Theme, shared state and UI helpers
# ============================================================================
DARK = dict(bg="#070B16", panel="#0B1222", card="#111A2E", card2="#18243F", line="#233354", text="#E8EEFB",
            muted="#98A8C9", acc="#22D3EE", acc_ink="#04202A", acc2="#A78BFA", warn="#FBBF24",
            crit="#F87171", ok="#34D399")
# Bright, clean and professional: light by default, a calm navy version via the toggle.
LIGHT = dict(bg="#FFFFFF", panel="#F8FAFC", card="#FFFFFF", card2="#F1F5F9", line="#DCE3EC", text="#0F172A",
             muted="#475569", acc="#1F5EFF", acc_ink="#FFFFFF", acc2="#0B7A76", warn="#B45309",
             crit="#D1293D", ok="#0B7D54")
PUBLIC_LIGHT = dict(bg="#FFFFFF", panel="#F8FAFC", card="#FFFFFF", card2="#F1F5F9", line="#DCE3EC", text="#0F172A",
                    muted="#475569", acc="#2F5BEA", acc_ink="#FFFFFF", acc2="#6D4AE0", warn="#C2650A",
                    crit="#D1293D", ok="#0B7D54")
PUBLIC = dict(bg="#0E1730", panel="#121E3D", card="#16244A", card2="#1E2F5C", line="#2E4377", text="#EAF0FF",
              muted="#A5B4D6", acc="#5B9BFF", acc_ink="#071225", acc2="#9B8CFF", warn="#F5B94A",
              crit="#FF7A8A", ok="#4FD6A0")
CONSOLE = dict(bg="#0D141F", panel="#121B2A", card="#172236", card2="#1F2D45", line="#2C3E5C", text="#E4EAF4",
               muted="#93A3BF", acc="#4DA3FF", acc_ink="#06101D", acc2="#35C2B8", warn="#F0B454",
               crit="#F0707D", ok="#4FCB9A")
SEV_TONE = {"Minor": "acc2", "Moderate": "warn", "High": "crit", "Extreme": "crit"}

DEFAULTS = dict(
    theme="Light", mode="home", page="Research Dashboard", ppage="Welcome", pick="99942 Apophis", preset="Apophis (hypothetical hit)",
    diameter=340, speed=12.6, angle=45, density=3200,
    city="New Delhi", use_custom=False, lat=28.6139, lon=77.2090, pop=1_000_000, dens=5_000, bg=SURROUND_DENS,
    defend=False, years=5.0, ships=10, nasa_key=os.environ.get("NASA_API_KEY", "DEMO_KEY"),
    nasa_range="Today", anthropic_key=os.environ.get("ANTHROPIC_API_KEY", ""), place_name="",
    real_query="", place_query="", place_pick=0, orbit_query="Apophis",
)


def init_state():
    for key, value in DEFAULTS.items():
        # Re-assigning keeps widget values alive when the user switches screens.
        st.session_state[key] = st.session_state.get(key, value)
    for key, value in dict(nasa=[], history=[], chat=[], loaded={}, nasa_tried=False, nasa_error="",
                           load_msg=None, places=[], place_msg=None, explored=set(), badges_seen=set(), tutor=[],
                           quiz_best=0, sims=0).items():
        st.session_state.setdefault(key, value)


def pal():
    """Colour palette for the current screen and theme (light or dark applies to every screen)."""
    light = is_light()
    if st.session_state.get("mode") == "research":
        return LIGHT if light else CONSOLE
    return PUBLIC_LIGHT if light else PUBLIC


def theme_picker(where):
    """Light / Dark switch. Light is the default."""
    where.radio("Theme", ["Light", "Dark"], key="theme", horizontal=True,
                format_func=lambda t: "☀️ Light" if t == "Light" else "🌙 Dark")


def is_light():
    return st.session_state.get("theme", "Light") == "Light"


def inject_css():
    c = pal()
    scheme = "light" if is_light() else "dark"
    glow_a, glow_b, shadow = (("rgba(0,0,0,0)", "rgba(0,0,0,0)", "rgba(15,23,42,.09)") if is_light()
                              else ("rgba(91,155,255,.10)", "rgba(53,194,184,.06)", "rgba(0,0,0,.40)"))
    css = f"""
    @import url('https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&display=swap');
    @import url('https://fonts.googleapis.com/css2?family=Sora:wght@600;700;800&display=swap');
    :root,.stApp {{color-scheme:{scheme}}}
    /* ---- surfaces ---- */
    .stApp,[data-testid="stApp"],[data-testid="stAppViewContainer"],[data-testid="stMain"],[data-testid="stHeader"],
    [data-testid="stBottom"],[data-testid="stBottom"]>div,[data-testid="stBottomBlockContainer"]
        {{background:{c['bg']}!important;color:{c['text']}}}
    .stApp,[data-testid="stAppViewContainer"]
        {{background-image:radial-gradient(circle at 8% 0%,{glow_a},transparent 38%),
          radial-gradient(circle at 100% 12%,{glow_b},transparent 36%)!important;background-attachment:fixed!important}}
    [data-testid="stDecoration"] {{display:none}}
    /* ---- sidebar page links (Astra_X, AI Staff ...): bigger, new font ---- */
    [data-testid="stSidebarNavLink"],
    [data-testid="stSidebarNavLink"] span:not([data-testid="stIconMaterial"]),
    [data-testid="stSidebarNav"] a,[data-testid="stSidebarNav"] a span:not([data-testid="stIconMaterial"])
        {{font-family:'Sora','Poppins','Segoe UI',sans-serif!important;font-size:21px!important;font-weight:700!important;
          letter-spacing:.2px}}
    [data-testid="stSidebarNavLink"] {{padding:.65rem .9rem!important;border-radius:12px!important;margin-bottom:4px}}
    [data-testid="stSidebarNavLink"][aria-current="page"] {{background:{c['card2']}!important;color:{c['acc']}!important}}
    [data-testid="stSidebarNavLink"][aria-current="page"] span {{color:{c['acc']}!important}}
    /* ---- funky type ---- */
    .stApp,.stApp p,.stApp li,.stApp label,.stApp h1,.stApp h2,.stApp h3,.stApp h4,.stApp button p,.stApp .stat,
    .stApp .tbl,.stApp .chip,.stApp [data-baseweb="tab"] p,.stApp input,.stApp textarea
        {{font-family:'Inter','Segoe UI',system-ui,sans-serif}}
    [data-testid="stIconMaterial"],.material-icons {{font-family:'Material Symbols Rounded','Material Icons'!important}}
    .stApp h1 {{font-weight:700;letter-spacing:-.4px}}
    .stApp h2,.stApp h3 {{font-weight:600}}
    [data-testid="stHeader"] *,[data-testid="stToolbar"] * {{color:{c['text']}}}
    [data-testid="stSidebar"],[data-testid="stSidebar"]>div:first-child,[data-testid="stSidebarContent"]
        {{background:{c['panel']}!important;border-right:1px solid {c['line']}}}
    [data-testid="stVerticalBlockBorderWrapper"] {{border-color:{c['line']}!important;border-radius:14px}}
    /* ---- text ---- */
    .stApp h1,.stApp h2,.stApp h3,.stApp h4,.stApp h5,.stApp h6,.stApp p,.stApp li,.stApp label,.stApp td,.stApp th,
    .stApp summary,.stApp legend,[data-testid="stWidgetLabel"] *,[data-testid="stMarkdownContainer"] *,
    [data-testid="stRadio"] *,[data-testid="stCheckbox"] *,[data-testid="stToggle"] *,[data-baseweb="tab"] *,
    [data-testid="stAlert"] *,[data-testid="stChatMessage"] *,[data-testid="stExpander"] summary * {{color:{c['text']}}}
    .stApp [data-testid="stCaptionContainer"],.stApp [data-testid="stCaptionContainer"] * {{color:{c['muted']}}}
    .stApp a {{color:{c['acc']}}}
    .stApp hr {{border-color:{c['line']}!important;background:{c['line']}}}
    /* ---- inputs ---- */
    [data-baseweb="input"],[data-baseweb="base-input"],[data-baseweb="textarea"],[data-baseweb="select"]>div,
    [data-testid="stChatInput"],[data-testid="stChatInput"]>div,[data-testid="stNumberInput"] button
        {{background:{c['card']}!important;color:{c['text']}!important;border-color:{c['line']}!important}}
    [data-baseweb="input"]:focus-within,[data-baseweb="textarea"]:focus-within,[data-baseweb="select"]>div:focus-within
        {{border-color:{c['acc']}!important;box-shadow:0 0 0 3px {shadow}!important}}
    [data-baseweb="input"] input,[data-baseweb="base-input"] input,textarea,[data-baseweb="select"] *,
    [data-baseweb="select"] input {{color:{c['text']}!important;-webkit-text-fill-color:{c['text']}!important}}
    [data-baseweb="select"] svg,[data-testid="stNumberInput"] svg,[data-testid="stExpander"] svg
        {{fill:{c['muted']}!important;color:{c['muted']}!important}}
    [data-baseweb="popover"],[data-baseweb="popover"]>div,[data-baseweb="menu"],[data-baseweb="popover"] ul,
    ul[role="listbox"] {{background:{c['card2']}!important;color:{c['text']}!important}}
    [data-baseweb="popover"] *,[data-baseweb="menu"] li,li[role="option"] {{color:{c['text']}!important}}
    li[role="option"]:hover,[data-baseweb="menu"] li:hover {{background:{c['line']}!important}}
    [data-baseweb="tooltip"]>div,[data-testid="stTooltipContent"] {{background:{c['card2']}!important}}
    [data-baseweb="tag"] {{background:{c['acc']}!important}}
    [data-baseweb="tag"] * {{color:{c['acc_ink']}!important}}
    [data-testid="stSliderThumbValue"] {{color:{c['acc']}!important}}
    [data-testid="stTickBarMin"],[data-testid="stTickBarMax"] {{color:{c['muted']}!important}}
    [data-testid="stSlider"] [role="slider"] {{background:{c['acc']}!important}}
    /* ---- tabs, expanders, uploader, chat, code ---- */
    [data-baseweb="tab-list"] {{border-bottom:1px solid {c['line']}}}
    [data-baseweb="tab"] {{background:transparent!important}}
    [data-baseweb="tab"][aria-selected="true"] * {{color:{c['acc']}!important}}
    [data-baseweb="tab-highlight"] {{background:{c['acc']}!important;height:3px!important}}
    [data-baseweb="tab-border"] {{background:{c['line']}!important}}
    [data-testid="stExpander"] details {{background:{c['card']}!important;border:1px solid {c['line']}!important;border-radius:10px}}
    [data-testid="stFileUploaderDropzone"] {{background:{c['card']}!important;border:1px dashed {c['line']}!important}}
    [data-testid="stFileUploaderDropzone"] * {{color:{c['text']}}}
    [data-testid="stFileUploaderDropzone"] small {{color:{c['muted']}!important}}
    [data-testid="stChatMessage"] {{background:{c['card']}!important;border:1px solid {c['line']};border-radius:12px}}
    .stApp pre,.stApp code,[data-testid="stCode"],[data-testid="stText"] {{background:{c['card2']}!important;color:{c['text']}!important}}
    [data-testid="stMarkdownContainer"] table {{border-collapse:collapse}}
    [data-testid="stMarkdownContainer"] th,[data-testid="stMarkdownContainer"] td {{border:1px solid {c['line']}!important;padding:6px 10px}}
    [data-testid="stMarkdownContainer"] thead tr {{background:{c['card2']}}}
    iframe {{border-radius:12px;border:1px solid {c['line']}}}
    iframe[height="0"] {{display:none;border:0}}
    /* ---- buttons (after the text rules so they win) ---- */
    .stButton button,.stDownloadButton button,.stFormSubmitButton button,[data-testid="stLinkButton"] a,
    [data-testid="stFileUploaderDropzone"] button
        {{background:{c['card2']};color:{c['text']};border:1px solid {c['line']};border-radius:10px;font-weight:600;
          transition:transform .12s ease,box-shadow .12s ease}}
    .stButton button:hover,.stDownloadButton button:hover,.stFormSubmitButton button:hover
        {{transform:translateY(-1px);box-shadow:0 4px 12px {shadow}}}
    .stButton button p,.stDownloadButton button p,.stFormSubmitButton button p,[data-testid="stLinkButton"] a p
        {{color:inherit}}
    .stButton button:hover,.stDownloadButton button:hover,.stFormSubmitButton button:hover,
    [data-testid="stLinkButton"] a:hover {{border-color:{c['acc']};color:{c['acc']}}}
    .stButton button:disabled,.stDownloadButton button:disabled {{opacity:.45}}
    .stButton button[kind="primary"],.stDownloadButton button[kind="primary"],.stFormSubmitButton button[kind="primary"],
    [data-testid="stBaseButton-primary"],[data-testid="stBaseButton-primaryFormSubmit"]
        {{background:{c['acc']}!important;color:{c['acc_ink']}!important;
          border-color:{c['acc']}!important;box-shadow:0 2px 8px {shadow}}}
    .stButton button[kind="primary"] p,.stDownloadButton button[kind="primary"] p,.stFormSubmitButton button[kind="primary"] p,
    [data-testid="stBaseButton-primary"] p {{color:{c['acc_ink']}!important}}
    .stButton button[kind="primary"]:hover,.stDownloadButton button[kind="primary"]:hover {{filter:brightness(1.1)}}
    /* ---- ASTRA-X components ---- */
    .card {{background:{c['card']};border:1px solid {c['line']};border-radius:14px;padding:16px;margin-bottom:12px;
          box-shadow:0 2px 10px {shadow}}}
    .grid {{display:grid;grid-template-columns:repeat(auto-fit,minmax(180px,1fr));gap:12px;margin-bottom:12px}}
    .stat {{background:{c['card']};border:1px solid {c['line']};border-top:3px solid {c['acc']};border-radius:12px;
          padding:14px;box-shadow:0 2px 10px {shadow}}}
    .stat .k {{font-size:12px;color:{c['muted']}}}
    .stat .v {{font-size:22px;font-weight:600;line-height:1.3;color:{c['text']}}}
    .chip {{display:inline-block;padding:2px 10px;border-radius:99px;font-size:12px;font-weight:600;border:1px solid {c['line']};background:{c['card2']}}}
    .tw {{overflow-x:auto;margin-bottom:12px}}
    .tbl {{width:100%;border-collapse:collapse;font-size:14px}}
    .tbl th,.tbl td {{text-align:left;padding:8px 10px;border:0;border-bottom:1px solid {c['line']}}}
    .tbl th {{color:{c['muted']};font-weight:600;border-bottom:2px solid {c['line']}}}
    .tbl tbody tr:hover {{background:{c['card2']}}}
    .bar {{height:10px;border-radius:99px;background:{c['card2']};overflow:hidden;margin:4px 0 10px}}
    .bar i {{display:block;height:100%}}
    """
    css += "".join(f".t-{k}{{color:{c[k]}!important}}" for k in ("acc", "acc2", "warn", "crit", "ok", "muted"))
    st.markdown(f"<style>{css}</style>", unsafe_allow_html=True)
    lock_browser_recolouring(scheme)


def lock_browser_recolouring(scheme):
    """Stop browser extensions (Dark Reader) and Chrome's auto-dark from recolouring the app.

    The app draws its own light and dark palettes, so a second, automatic inversion on top of the Light theme
    makes it look dark (and washes out the Dark one). These tags opt the page out; they are refreshed on every run.
    """
    content = "only light" if scheme == "light" else "dark"
    components.html(
        "<script>try{const d=window.parent.document;"
        "d.querySelectorAll('meta[name=darkreader-lock],meta[name=color-scheme]').forEach(m=>m.remove());"
        "const a=d.createElement('meta');a.name='darkreader-lock';d.head.appendChild(a);"
        f"const b=d.createElement('meta');b.name='color-scheme';b.content='{content}';d.head.appendChild(b);"
        f"d.documentElement.style.colorScheme='{content}';"
        "}catch(e){}</script>", height=0)


def html(s):
    st.markdown(s, unsafe_allow_html=True)


def chip(text, tone="muted"):
    return f'<span class="chip t-{tone}">{escape(str(text))}</span>'


def stats(items):
    """items: (label, value[, note])"""
    cells = []
    for item in items:
        label, value, note = (list(item) + [""])[:3]
        cells.append(f'<div class="stat"><div class="k">{escape(str(label))}</div><div class="v">{escape(str(value))}</div>'
                     f'<div class="k">{escape(str(note))}</div></div>')
    html(f'<div class="grid">{"".join(cells)}</div>')


class Raw(str):
    """Marks a table cell that is already safe HTML (e.g. a chip)."""


def table(headers, rows):
    def cell(v):
        return v if isinstance(v, Raw) else escape(str(v))
    head = "".join(f"<th>{cell(h)}</th>" for h in headers)
    body = "".join("<tr>" + "".join(f"<td>{cell(v)}</td>" for v in row) + "</tr>" for row in rows)
    html(f'<div class="tw"><table class="tbl"><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>')


def bar(fraction, tone="acc"):
    width = max(0.0, min(1.0, fraction)) * 100
    html(f'<div class="bar"><i style="width:{width:.1f}%;background:{pal()[tone]}"></i></div>')


def title(heading, sub):
    st.title(heading)
    st.caption(sub)


def style_fig(fig, height=340, **layout):
    c = pal()
    base = dict(height=height, margin=dict(l=10, r=10, t=36, b=10), paper_bgcolor="rgba(0,0,0,0)",
                plot_bgcolor="rgba(0,0,0,0)", font=dict(color=c["text"]),
                hoverlabel=dict(bgcolor=c["card2"], bordercolor=c["line"], font=dict(color=c["text"])),
                modebar=dict(bgcolor="rgba(0,0,0,0)", color=c["muted"], activecolor=c["acc"]))
    base.update(layout)
    fig.update_layout(**base)
    axis = dict(gridcolor=c["line"], zerolinecolor=c["muted"], linecolor=c["line"], tickfont=dict(color=c["text"]))
    fig.update_xaxes(**axis)
    fig.update_yaxes(**axis)
    axis3d = dict(gridcolor=c["line"], zerolinecolor=c["muted"], linecolor=c["line"],
                  backgroundcolor="rgba(0,0,0,0)", showbackground=False)
    fig.update_scenes(xaxis=axis3d, yaxis=axis3d, zaxis=axis3d)
    fig.update_polars(bgcolor="rgba(0,0,0,0)",
                      radialaxis=dict(gridcolor=c["line"], linecolor=c["line"], tickfont=dict(color=c["text"])),
                      angularaxis=dict(gridcolor=c["line"], linecolor=c["line"]))
    return fig


PLOT_CONFIG = {"displaylogo": False, "responsive": True}


def show(fig, key, select=False):
    """Draw an interactive Plotly chart. With select=True a click returns the selection event (else None)."""
    kwargs = dict(theme=None, key=key, config=PLOT_CONFIG, **wide(st.plotly_chart))
    if select:
        fig.update_layout(clickmode="event+select")
        try:
            return st.plotly_chart(fig, on_select="rerun", **kwargs)
        except Exception:  # older Streamlit without selection events
            pass
    st.plotly_chart(fig, **kwargs)
    return None


def picked_points(event):
    """Points the user clicked on a chart drawn with show(select=True)."""
    try:
        return list(event["selection"]["points"])
    except Exception:
        return []


def hbar(names, values, text, heading, key, color=None, log=False, height=240, select=False):
    c = pal()
    fig = go.Figure(go.Bar(x=values, y=names, orientation="h", text=text, textposition="auto",
                           marker_color=color or c["acc"], hovertemplate="%{y}: %{x:,.4g}<extra></extra>"))
    style_fig(fig, height, title=heading)
    fig.update_yaxes(autorange="reversed")
    if log:
        fig.update_xaxes(type="log")
    return show(fig, key, select=select)


def presets():
    out = dict(PRESETS)
    for n, p in st.session_state.get("loaded", {}).items():
        out[f"Real: {n}"] = (p["diameter"], p["speed"], 45, p["density"])
    for a in st.session_state.get("nasa", [])[:25]:
        out[f"NASA: {a['name']}"] = (a["diameter"], a["v_hit"], 45, 3000)
    return out


def apply_preset():
    values = presets().get(st.session_state["preset"])
    if values:
        d, v, a, rho = values
        st.session_state.update(diameter=int(d), speed=float(v), angle=int(a), density=int(rho))


def scenario():
    s = st.session_state
    if s["use_custom"]:
        city, lat, lon, pop, dens = s.get("place_name") or "Custom location", s["lat"], s["lon"], int(s["pop"]), int(s["dens"])
    else:
        city = s["city"]
        lat, lon, pop, dens = CITIES[city]
    name = s["preset"]
    base = presets().get(name)
    edited = bool(base) and (s["diameter"], s["speed"], s["angle"], s["density"]) != (base[0], base[1], base[2], base[3])
    probability = None
    if base and not edited:  # a real probability applies only to the unedited real object
        if name.startswith("Real: "):
            probability = (s["loaded"].get(name[6:]) or {}).get("probability")
        elif name.startswith("NASA: "):
            sentry, _ = get_sentry()
            match = match_sentry(name[6:], {o["des"]: o for o in sentry or []})
            probability = match["ip"] if match else None
    if edited:
        name = f"{name}, edited"
    return dict(name=name, city=city, lat=lat, lon=lon, pop=pop, dens=dens, bg=int(s["bg"]), diameter=int(s["diameter"]),
                speed=float(s["speed"]), angle=int(s["angle"]), density=int(s["density"]),
                years=float(s["years"]), ships=int(s["ships"]), probability=probability)


def current():
    return run(scenario())


def record(r):
    """Keep the last 8 distinct simulations for Mission Control."""
    key = (r["name"], r["city"], r["diameter"], r["speed"], r["angle"], r["density"])
    history = [h for h in st.session_state["history"] if h["key"] != key]
    history.insert(0, {"key": key, "time": datetime.datetime.now().strftime("%H:%M"), "result": r})
    st.session_state["history"] = history[:8]


def context_line(r):
    html(chip(f"Context: {r['name']} → {r['city']}", "acc2") +
         ' <span class="t-muted">Change it on the Impact Physics screen.</span>')


def go_to(page):
    st.session_state["page"] = page


def simulate_nasa(name):
    """Load a NASA-feed asteroid into the simulator and open Impact Physics."""
    st.session_state["preset"] = f"NASA: {name}"
    apply_preset()
    st.session_state["page"] = "Impact Physics"


def retarget(city):
    """Aim the current asteroid at one of the reference cities."""
    st.session_state.update(city=city, use_custom=False)


def synced(widget, label, key, default, *args, **kwargs):
    """A keyed widget that follows `default` when the scenario changes, but keeps the person's own edits otherwise."""
    s = st.session_state
    tag = f"{key}__default"
    if key not in s or s.get(tag) != default:
        s[key], s[tag] = default, default
    return widget(label, *args, key=key, **kwargs)


def catalogue():
    """Asteroids available for ranking."""
    if st.session_state["nasa"]:
        return [{"name": a["name"], "diameter": a["diameter"], "speed": a["v_hit"]} for a in st.session_state["nasa"]]
    return [{"name": n, "diameter": v[0], "speed": v[1]} for n, v in PRESETS.items() if n != "Custom"]


# ============================================================================
# Screens: Mission Control, AI Assistant
# ============================================================================
def get_sentry():
    """(sorted live Sentry list, None) or (None, error type name)."""
    try:
        return sentry_sorted(), None
    except Exception as exc:
        return None, type(exc).__name__


def load_feed():
    s = st.session_state
    s["nasa_tried"] = True
    days = {"Today": 1, "7 days": 7, "30 days": 30}[s["nasa_range"]]
    try:
        s["nasa"] = _fetch(days, s["nasa_key"] or "DEMO_KEY")
        s["nasa_span"], s["nasa_error"] = s["nasa_range"], ""
    except Exception as exc:
        # Only the error type is shown: request errors can contain the API key in the URL.
        s["nasa_error"] = (f"Could not load the NASA feed ({type(exc).__name__}). Check the connection and "
                           "rate limit, or enter your own free key from api.nasa.gov.")


def open_xai(label):
    st.session_state.update(page="Explainable AI", xai_choice=label)


def load_real():
    s = st.session_state
    query = (s.get("real_query") or "").strip()
    if not query:
        s["load_msg"] = ("warning", "Type an asteroid name, number or designation, e.g. Apophis, 433 or 2024 YR4.")
        return
    try:
        p = load_asteroid(query, float(s["speed"]))
    except LookupError as exc:
        s["load_msg"] = ("warning", str(exc))
    except Exception as exc:
        s["load_msg"] = ("error", f"JPL could not be reached ({type(exc).__name__}). Check the connection.")
    else:
        s["loaded"][p["name"]] = p
        s["preset"] = f"Real: {p['name']}"
        apply_preset()
        extra = (f" JPL Sentry lists it with impact probability {p['probability']:.2e}." if p["probability"]
                 else " It is not on the JPL Sentry list.")
        s["load_msg"] = ("success", f"Loaded {p['name']}: {p['diameter']:,} m, {p['density']:,} kg/m³, "
                                    f"{p['speed']:.1f} km/s." + extra)


def run_place_search():
    s = st.session_state
    s["place_pick"] = 0
    try:
        s["places"] = search_places((s.get("place_query") or "").strip())
        s["place_msg"] = None if s["places"] else ("warning", "No place found with that name.")
    except Exception as exc:
        s["places"], s["place_msg"] = [], ("error", f"Place search failed ({type(exc).__name__}).")


def use_place():
    s = st.session_state
    p = s["places"][s["place_pick"]]
    try:
        area = place_density(p["lat"], p["lon"])
    except Exception:
        area = None
    pop = p["pop"]
    notes = []
    if pop:
        s["pop"] = int(min(50_000_000, max(1_000, pop)))
        notes.append(f"population {pop:,} (GeoNames)")
    else:
        notes.append("population unknown: enter it below")
    if pop and area and area > 0:
        s["dens"] = int(min(50_000, max(10, round(pop / area))))
        notes.append(f"city boundary {area:,.0f} km² (OpenStreetMap) gives {s['dens']:,} people/km²")
    else:
        notes.append("boundary area unavailable: enter people/km² below")
    s.update(use_custom=True, lat=float(p["lat"]), lon=float(p["lon"]), place_name=p["label"])
    s["place_msg"] = ("success", f"{p['label']}: " + "; ".join(notes) + ".")


@st.cache_data(ttl=3600, show_spinner="Contacting NASA…")
def _fetch(days, key):
    return fetch(days, key)


def mission_control():
    title("Research Dashboard", "Live near-Earth objects from NASA NeoWs and impact risk from JPL Sentry")
    c1, c2, c3 = st.columns([2, 2, 1])
    c1.radio("Range (from today)", ["Today", "7 days", "30 days"], horizontal=True, key="nasa_range")
    c2.text_input("NASA API key", key="nasa_key", type="password",
                  help="DEMO_KEY works but is rate limited. Free keys: api.nasa.gov (or set NASA_API_KEY).")
    c3.button("Load NASA feed", type="primary", on_click=load_feed)
    if not st.session_state["nasa"] and not st.session_state["nasa_tried"]:
        with st.spinner("Contacting NASA…"):
            load_feed()

    feed = st.session_state["nasa"]
    sentry, s_err = get_sentry()
    by_des = {o["des"]: o for o in sentry or []}
    history = st.session_state["history"]
    if st.session_state["nasa_error"]:
        st.error(st.session_state["nasa_error"])
    rated = []
    if feed:
        span = st.session_state.get("nasa_span", "Today")
        st.success(f"Live NASA data: {len(feed)} objects, range '{span}'.")
        rated = [dict(a, mt=energy_mt(a["diameter"], a["v_hit"], 45, 3000), match=match_sentry(a["name"], by_des))
                 for a in feed]
        for a in rated:
            a["sev"] = severity(a["mt"])
    closest = min(rated, key=lambda a: a["miss_ld"]) if rated else None
    worst = max(rated, key=lambda a: a["mt"]) if rated else None
    on_sentry = sum(1 for a in rated if a["match"])
    stats([
        ("Asteroids", len(rated) if rated else "No data", "live NASA feed" if rated else "feed not loaded"),
        ("Closest approach", f"{closest['miss_ld']:.1f} LD" if closest else "—", closest["name"] if closest else ""),
        ("Highest severity if it hit", worst["name"] if worst else "—",
         f"{worst['sev']} · {on_sentry} of {len(rated)} on JPL Sentry" if worst else ""),
        ("Simulation status", "Completed" if history else "Not run yet",
         f"{history[0]['result']['name']} → {history[0]['result']['city']}" if history else "Open Impact Physics"),
    ])

    if rated:
        left, right = st.columns([2, 1])
        with left:
            st.subheader("Asteroid field around Earth")
            ev = _field(rated[:25], {"Today": 1, "7 days": 7, "30 days": 30}[span])
            st.caption("Radius = miss distance (log scale, lunar distances). Dot size = estimated diameter. "
                       "Angle = approach date within the range (start at 0°, end near 330°). Click a dot to inspect it.")
            names = [a["name"] for a in rated[:25]]
            clicked = [names[p["curve_number"] - 1] for p in picked_points(ev)
                       if 1 <= (p.get("curve_number") or 0) <= len(names)]
            if clicked and clicked[0] != st.session_state.get("field_last_click"):
                st.session_state["field_pick"] = st.session_state["field_last_click"] = clicked[0]
            if st.session_state.get("field_pick") not in names:
                st.session_state["field_pick"] = names[0]
            pick = st.selectbox("Inspect an object (or click its dot)", names, key="field_pick")
            obj = next(a for a in rated if a["name"] == pick)
            stats([("Approach", obj["date"], f"miss distance {obj['miss_ld']:.1f} LD"),
                   ("Diameter", f"{obj['diameter']:,} m", f"range {obj['dmin']:,}–{obj['dmax']:,} m"),
                   ("Energy if it hit", f"{obj['mt']:,.1f} Mt", f"severity {obj['sev']}"),
                   ("Impact speed (est.)", f"{obj['v_hit']} km/s",
                    "flagged potentially hazardous" if obj["hazardous"] else "not flagged hazardous")])
            st.button("Simulate this asteroid", on_click=simulate_nasa, args=(pick,), key="sim_picked")
        with right:
            st.subheader("Risk summary")
            st.markdown(f"**{worst['name']}** has the highest severity: **{worst['sev']}**. At about {worst['diameter']:,} m "
                        f"and {worst['v_hit']} km/s, an impact would release about **{worst['mt']:,.0f} Mt** "
                        "(assuming 45° and 3,000 kg/m³).")
            st.markdown("**Severity** says how bad an impact would be. **Likelihood** says how probable it is. "
                        "The two are never merged, and a close approach is not an impact.")
            st.button("See why this rating", type="primary", on_click=open_xai, args=(f"NASA: {worst['name']}",))
        st.subheader("Asteroid list")
        table(["Asteroid", "Approach", "Diameter", "Impact speed (est.)", "Miss distance", "Energy if it hit",
               "Severity", "JPL Sentry"],
              [[a["name"], a["date"], f"{a['diameter']:,} m", f"{a['v_hit']} km/s", f"{a['miss_ld']:.1f} LD",
                f"{a['mt']:,.1f} Mt", Raw(chip(a["sev"], SEV_TONE[a["sev"]])),
                f"{a['match']['ip']:.1e}" if a["match"] and a["match"]["ip"] else "not listed"] for a in rated[:15]])

    st.subheader("Highest calculated impact risk (JPL Sentry, live)")
    if sentry is None:
        st.warning(f"JPL Sentry could not be reached ({s_err}).")
    else:
        top = [o for o in sentry if o["ip"] and o["ps_cum"] is not None][:10]
        table(["Object", "Impact probability", "Possible years", "Diameter", "Palermo (cum.)", "Torino (max)",
               "Energy if it hit"],
              [[o["name"], f"{o['ip']:.1e} (1 in {1 / o['ip']:,.0f})", o["years"],
                f"{o['diameter']:,} m" if o["diameter"] else "—", f"{o['ps_cum']:+.2f}",
                f"{o['ts_max']:.0f}" if o["ts_max"] is not None else "—",
                f"{energy_mt(o['diameter'], impact_speed(o['v_inf']), 45, 3000):,.0f} Mt"
                if o["diameter"] and o["v_inf"] else "—"] for o in top])
        st.caption(f"{len(sentry)} objects currently have a non-zero impact probability on JPL's Sentry list. "
                   "Palermo below 0 means lower than the background risk; Torino 0 means no unusual hazard. "
                   "Energy uses the Sentry diameter, a 45° angle and an assumed 3,000 kg/m³.")

    st.subheader("Recently analyzed")
    if not history:
        st.caption("Nothing yet in this session.")
    else:
        table(["Asteroid", "Target", "Diameter", "Energy", "Severity", "Deaths (est.)", "Time"],
              [[h["result"]["name"], h["result"]["city"], f"{h['result']['diameter']:,} m",
                f"{h['result']['megatons']:,.1f} Mt", severity(h["result"]["megatons"]),
                f"{h['result']['deaths']:,.0f}", h["time"]] for h in history])
        last = history[0]["result"]
        st.subheader("Latest simulation result")
        stats([("Energy released", f"{last['megatons']:,.0f} Mt"),
               ("Crater", "Airburst" if last["airburst"] else f"{last['crater_km']:.1f} km"),
               ("Light-damage radius", f"{last['radii']['Light damage']:,.1f} km"),
               ("Estimated deaths", f"{last['deaths']:,.0f}")])
    st.button("Open Impact Physics", on_click=go_to, args=("Impact Physics",))


def _field(objects, span_days):
    c = pal()
    tone = {"Minor": c["acc2"], "Moderate": c["warn"], "High": c["crit"], "Extreme": c["crit"]}
    today = datetime.date.today()
    fig = go.Figure()
    fig.add_trace(go.Scatterpolar(r=[0], theta=[0], mode="markers+text", text=["Earth"], textposition="bottom center",
                                  marker=dict(size=18, color=c["acc"]), name="Earth", showlegend=False))
    for a in objects:
        try:
            offset = (datetime.date.fromisoformat(a["date"]) - today).days
        except ValueError:
            offset = 0
        theta = 330 * min(1.0, max(0.0, offset / max(1, span_days - 1))) if span_days > 1 else 0
        fig.add_trace(go.Scatterpolar(
            r=[math.log10(1 + a["miss_ld"])], theta=[theta], mode="markers", name=a["name"],
            marker=dict(size=max(7, min(28, 4 * math.log2(1 + a["diameter"] / 10))), color=tone[a["sev"]]),
            hovertext=f"{a['name']}<br>{a['date']} · {a['diameter']} m · {a['miss_ld']:.1f} LD · {a['sev']}",
            hoverinfo="text", showlegend=False))
    ticks = [1, 5, 20, 50, 200]
    style_fig(fig, 430, polar=dict(
        bgcolor="rgba(0,0,0,0)", angularaxis=dict(visible=False),
        radialaxis=dict(tickvals=[math.log10(1 + t) for t in ticks], ticktext=[f"{t} LD" for t in ticks],
                        gridcolor=c["line"])))
    return show(fig, "field", select=True)


def ai_assistant():
    title("Research Assistant", "Answers are computed from your current simulation.")
    r = current()
    record(r)
    context_line(r)
    left, right = st.columns([2, 1])
    question = None
    with right:
        st.subheader("Simulation context")
        stats([("Diameter", f"{r['diameter']:,} m"), ("Speed", f"{r['speed']} km/s"),
               ("Angle · density", f"{r['angle']}° · {r['density']:,}"), ("Energy", f"{r['megatons']:,.0f} Mt")])
        st.subheader("Suggested questions")
        for i, q in enumerate(SUGGESTED):
            if st.button(q, key=f"suggest_{i}"):
                question = q
        with st.expander("Optional: answer with Claude"):
            api_key = st.text_input("Anthropic API key (or set ANTHROPIC_API_KEY)", type="password", key="anthropic_key")
            st.caption("With a key, your questions and the simulation values are sent to Anthropic and billed "
                       "to your account. Without one, built-in answers are used.")
    with left:
        typed = st.chat_input("Ask about this asteroid or simulation…")
        question = typed or question
        if question:
            chat = st.session_state["chat"]
            try:
                if api_key:
                    history = [{"role": m["role"], "content": m["text"]} for m in chat[-8:]]
                    while history and history[0]["role"] != "user":
                        history.pop(0)
                    history.append({"role": "user", "content": question})
                    text, source = ask_claude(history, r, api_key), "Claude + simulation context"
                else:
                    text, source = answer(question, r, catalogue(), get_sentry()[0])
            except Exception as exc:
                text, source = answer(question, r, catalogue(), get_sentry()[0])
            chat += [{"role": "user", "text": question}, {"role": "assistant", "text": text, "source": source}]
        if not st.session_state["chat"]:
            st.info("Ask a question or pick a suggestion.")
        for message in st.session_state["chat"]:
            with st.chat_message(message["role"]):
                st.markdown(message["text"])
                if message.get("source"):
                    html(chip(f"Grounded in: {message['source']}"))
        if st.session_state["chat"]:
            md = "# ASTRA-X AI analysis\n\n" + context_text(r) + "\n\n" + "\n\n".join(
                f"**{'Question' if m['role'] == 'user' else 'Answer'}:** {m['text']}" for m in st.session_state["chat"])
            a, b, c = st.columns(3)
            a.download_button("Download PDF", text_pdf("AI analysis", md.replace("**", "").replace("# ", "")),
                              "astrax_analysis.pdf", "application/pdf", type="primary")
            b.download_button("Download Markdown", md, "astrax_analysis.md", "text/markdown")
            c.button("Clear chat", on_click=lambda: st.session_state.update(chat=[]))


def impact_simulator():
    title("Impact Physics", "Configurable impact modelling: energy, crater, damage radii and exposure.")
    left, right = st.columns([1, 2])
    with left:
        st.subheader("Asteroid")
        with st.expander("Load a real asteroid (JPL SBDB / CAD / Sentry)"):
            st.text_input("Name, number or designation", key="real_query", placeholder="Apophis, 433, 2024 YR4")
            st.button("Look up", on_click=load_real)
            if st.session_state["load_msg"]:
                getattr(st, st.session_state["load_msg"][0])(st.session_state["load_msg"][1])
        options = list(presets())
        if st.session_state["preset"] not in options:
            st.session_state["preset"] = "Custom"
        st.selectbox("Preset scenario", options, key="preset", on_change=apply_preset,
                     help="Load the NASA feed on the Research Dashboard to add real asteroids here.")
        st.button("Reset to preset values", on_click=apply_preset, key="reset_preset",
                  help="Puts diameter, speed, angle and density back to the selected preset.")
        st.number_input("Diameter (m)", 1, 1_000_000, key="diameter")
        st.slider("Speed (km/s)", 11.0, 72.0, key="speed", step=0.1)
        st.slider("Impact angle (°)", 5, 90, key="angle")
        st.number_input("Density (kg/m³)", 500, 8000, key="density")
        real = st.session_state["loaded"].get(st.session_state["preset"][6:]) \
            if st.session_state["preset"].startswith("Real: ") else None
        if real:
            st.caption(f"Diameter: {real['diameter_src']}. Density: {real['density_src']}. Speed: {real['speed_src']}. "
                       "Impact angle is not known for a real object: 45° is the most likely angle.")
        st.subheader("Location")
        with st.expander("Search any place in the world"):
            st.text_input("Place name", key="place_query", placeholder="Pune, Kyoto, Lagos…")
            st.button("Search", on_click=run_place_search)
            places = st.session_state["places"]
            if places:
                st.selectbox("Result", range(len(places)), key="place_pick",
                             format_func=lambda i: places[i]["label"] + (f" · pop. {places[i]['pop']:,}" if places[i]["pop"] else ""))
                st.button("Use this place", on_click=use_place)
            if st.session_state["place_msg"]:
                getattr(st, st.session_state["place_msg"][0])(st.session_state["place_msg"][1])
        st.number_input("People per km² around the city (outside it)", 0, 20_000, key="bg", step=50,
                        help="Thin suburban and rural population beyond the city boundary. Larger impacts reach "
                             "these people, so the zone counts and deaths keep growing with size.")
        st.checkbox("Use my own latitude / longitude", key="use_custom")
        if st.session_state["use_custom"]:
            st.number_input("Latitude", -90.0, 90.0, key="lat", format="%.4f")
            st.number_input("Longitude", -180.0, 180.0, key="lon", format="%.4f")
            st.number_input("Population of the area", 1_000, 50_000_000, key="pop", step=100_000)
            st.number_input("People per km²", 10, 50_000, key="dens", step=100)
        else:
            st.selectbox("Target city (reference cities)", list(CITIES), key="city")
        st.subheader("Defense")
        st.checkbox("Defense mode: apply my spacecraft to the map", key="defend")
        st.slider("Years of warning", 0.0, 20.0, key="years", step=0.5)
        st.slider("Impactor spacecraft", 0, 200, key="ships")

    r = current()
    record(r)
    saved = st.session_state["defend"] and r["deflects"]
    with right:
        if saved:
            st.success(f"DEFLECTED. {r['ships']} spacecraft and {r['years']} years of warning saved {r['city']}.")
        else:
            st.error(f"A {r['diameter']:,} m asteroid hits {r['city']}: about {r['deaths']:,.0f} people would die "
                     f"and {sum(r['people'].values()):,.0f} would be in the damage zones.")
            st.caption(f"Population model: the city as a uniform disc, plus {r['bg']:,} people/km² on the land around it. "
                       "Change that density under Location.")
        stats([("Energy released", f"{r['megatons']:,.1f} Mt"),
               ("Hiroshima bombs", f"{r['megatons'] / HIROSHIMA_MT:,.0f}"),
               ("Tsar Bombas (50 Mt)", f"{r['megatons'] / TSAR_BOMBA_MT:,.1f}"),
               ("Crater", crater_text(r))])
        view = st.radio("Map view", ["Damage zones", "Population", "Blast timing"], horizontal=True)
        _map(r, saved, view)
        if r.get("probability"):
            st.info(f"JPL Sentry lists this object with an impact probability of {r['probability']:.2e} "
                    f"(1 in {1 / r['probability']:,.0f}).")
        if not saved:
            stats([(f"{z} · {r['radii'][z]:,.1f} km", f"{r['people'][z]:,.0f}",
                    f"people in this ring · {DEATH_RATE[z]:.0%} fatality assumed") for z in ZONES])
        st.subheader("More impact facts")
        stats([("Earthquake magnitude", f"{r['magnitude']:.1f}", "Collins et al. (2005) relation, includes a ~0.01 % seismic efficiency"),
               ("Blast reaches edge of light damage", f"{r['blast_minutes']:.1f} min", "at the speed of sound"),
               ("How often this size hits Earth", r["interval"], "Brown et al., 2002 fit")])

    st.subheader("Which city would suffer most?")
    rows = []
    for name, (_, _, pop, dens) in CITIES.items():
        people, deaths = casualties(r["radii"], pop, dens, r.get("bg", SURROUND_DENS))
        rows.append({"City": name, "Population": pop, "People in damage zones": round(sum(people.values())),
                     "Estimated deaths": round(deaths)})
    ranking = pd.DataFrame(rows).sort_values("Estimated deaths", ascending=False)
    a, b = st.columns(2)
    with a:
        ev = hbar(list(ranking["City"]), list(ranking["Estimated deaths"]),
                  [f"{v / 1e6:.2f} M" for v in ranking["Estimated deaths"]], "Estimated deaths", "ranking",
                  height=320, select=True)
        hit = picked_points(ev)
        idx = hit[0].get("point_index") if hit else None
        if isinstance(idx, int) and 0 <= idx < len(ranking):
            target = ranking.iloc[idx]["City"]
            st.button(f"Drop it on {target} instead", on_click=retarget, args=(target,), key="retarget")
    with b:
        table(list(ranking.columns), [[row[0], *[f"{v:,}" for v in row[1:]]]
                                      for row in ranking.itertuples(index=False)])
    st.caption("Same asteroid dropped on each reference city centre (approximate city-proper population and density).")

    report = text_report(r)
    st.download_button("Download impact report (.txt)", report, "asteroid_impact_report.txt", "text/plain")
    with st.expander("Preview report"):
        st.text(report)


def _map(r, saved, view):
    radii = r["radii"]
    zoom = 10 if saved else max(1, min(12, int(np.log2(20000 / radii["Light damage"]))))
    center = [r["lat"], r["lon"]]
    # Plain OpenStreetMap tiles need no API key (the CARTO basemaps now do).
    m = folium.Map(location=center, zoom_start=zoom, tiles="OpenStreetMap")
    colors = {"Light damage": "yellow", "Heavy damage": "orange", "Total destruction": "red"}
    if saved:
        folium.Circle(center, radius=5000, color="green", fill=True, fill_opacity=0.3,
                      tooltip=f"{r['city']} is safe").add_to(m)
    else:
        for name, color in colors.items():
            minutes = radii[name] / SOUND_SPEED_KMS / 60
            tip = (f"{name}: blast arrives after about {minutes:.1f} min" if view == "Blast timing"
                   else f"{name}: {radii[name]:,.1f} km, ~{r['people'][name]:,.0f} people")
            kwargs = dict(radius=radii[name] * 1000, color=color, fill=True,
                          fill_opacity=0.35 if view == "Damage zones" else 0.12, tooltip=tip)
            if view == "Blast timing":
                kwargs["popup"] = f"{minutes:.1f} min"
            folium.Circle(center, **kwargs).add_to(m)
    if view == "Population":
        city_km = (r["pop"] / r["dens"] / np.pi) ** 0.5
        folium.Circle(center, radius=float(city_km) * 1000, color="blue", fill=True, fill_opacity=0.35,
                      tooltip=f"City footprint: {city_km:.1f} km radius, {r['pop']:,} people").add_to(m)
    folium.Marker(center, tooltip=f"Target: {r['city']}").add_to(m)
    try:
        components.html(m.get_root().render(), height=530)
    except Exception as exc:
        st.warning(f"The street map could not be drawn ({type(exc).__name__}). The rings below still work.")
    with st.expander("Damage rings (drawn locally, works without internet)", expanded=False):
        c = pal()
        ring = go.Figure()
        for zone, tone, opacity in [("Light damage", "warn", 0.12), ("Heavy damage", "warn", 0.3),
                                    ("Total destruction", "crit", 0.5)]:
            rad = radii[zone]
            ring.add_shape(type="circle", x0=-rad, y0=-rad, x1=rad, y1=rad, line_color=c[tone], fillcolor=c[tone],
                           opacity=opacity)
        lim = radii["Light damage"] * 1.1
        style_fig(ring, 380)
        ring.update_xaxes(range=[-lim, lim], title="km")
        ring.update_yaxes(range=[-lim, lim], scaleanchor="x", title="km")
        show(ring, "ring_fallback")
    if view == "Blast timing" and not saved:
        st.caption(" · ".join(f"{z}: {radii[z] / SOUND_SPEED_KMS / 60:.1f} min" for z in ZONES))


# ---- 3D viewer -------------------------------------------------------------
TEXTURES = {"Carbonaceous": ("#1D212A", "#5B6270"), "Silicate": ("#5E554B", "#B0A392"),
            "Metallic": ("#6E7A8E", "#E2E9F5"), "Mixed": ("#3A404E", "#B8C4D6")}


def asteroid_mesh(details=True, n=70, seed=7, axes=(1.25, 1.0, 0.85)):
    """Procedural lumpy body with craters. Returns x, y, z (mean radius about 1) and a surface value in [0, 1]."""
    rng = np.random.default_rng(seed)
    theta, phi = np.meshgrid(np.linspace(0, np.pi, n), np.linspace(0, 2 * np.pi, 2 * n))
    unit = np.stack([np.sin(theta) * np.cos(phi), np.sin(theta) * np.sin(phi), np.cos(theta)])
    radius = np.ones_like(theta)
    for _ in range(14):  # broad lumps
        direction = rng.normal(size=3)
        direction /= np.linalg.norm(direction)
        radius += rng.uniform(-0.09, 0.11) * np.exp(-(1 - np.tensordot(direction, unit, 1)) * 5)
    shade = np.full_like(theta, 0.55)
    if details:
        for _ in range(45):  # craters
            direction = rng.normal(size=3)
            direction /= np.linalg.norm(direction)
            size = rng.uniform(0.07, 0.28)
            angle = np.arccos(np.clip(np.tensordot(direction, unit, 1), -1, 1))
            bowl = np.clip(1 - (angle / size) ** 2, 0, None)
            radius -= 0.22 * size * bowl
            shade -= 0.25 * bowl
        shade += rng.normal(0, 0.06, theta.shape)
    x, y, z = radius * unit * np.array(axes)[:, None, None]
    return x, y, z, np.clip(shade, 0, 1)


def viewer_3d():
    title("3D Asteroid Viewer", "Inspect a visualization model. Drag to rotate, scroll to zoom.")
    r = current()
    context_line(r)
    real = st.session_state["loaded"].get(st.session_state["preset"][6:]) \
        if st.session_state["preset"].startswith("Real: ") else None
    extent = real["extent"] if real and real.get("extent") else None
    best = next(iter(density_scores(r["density"])))
    default_texture = {"Stony-iron": "Mixed"}.get(best, best)
    left, right = st.columns([2, 1])
    with right:
        preset = st.radio("Texture preset", list(TEXTURES), index=list(TEXTURES).index(default_texture))
        details = st.checkbox("Surface details", True)
        composition = st.checkbox("Composition distribution", True)
        shares = (1.0, 1.0, 1.0)
        if composition and preset == "Mixed":
            st.caption("Share of each material on the surface (set by you; no data exists for this).")
            shares = (st.slider("Silicate-like %", 0, 100, 34), st.slider("Metallic %", 0, 100, 33),
                      st.slider("Carbonaceous-like %", 0, 100, 33))
        view = st.radio("Viewing angle", ["Oblique", "Top", "Side"], horizontal=True)
        zoom = st.slider("Zoom (%)", 25, 400, 100, 5)
        items = [("Diameter", f"{r['diameter']:,} m"), ("Mass", f"{r['mass']:.2e} kg")]
        if extent:
            items.append(("Measured extent", f"{extent[0]:.2f} × {extent[1]:.2f} × {extent[2]:.2f} km", "JPL SBDB"))
        if real and real.get("rot_per"):
            items.append(("Rotation period", f"{real['rot_per']:.2f} h", "JPL SBDB"))
        stats(items)
        st.caption("Texture preset follows the current density. The surface is procedural, not imagery.")
    with left:
        mean = sum(extent) / 3 if extent else None
        axes = tuple(e / mean for e in extent) if extent else (1.25, 1.0, 0.85)
        x, y, z, shade = asteroid_mesh(details, axes=axes)
        dark, bright = TEXTURES[preset]
        scale, surface = [[0, dark], [1, bright]], shade
        if composition and preset == "Mixed":
            field = np.sin(2.3 * x + 1.1) + np.sin(3.1 * y - 0.4) + np.sin(2.7 * z + 2.0)
            total = max(1, sum(shares))
            q1 = shares[0] / total
            q2 = min(1.0, q1 + shares[1] / total)
            c1, c2 = np.quantile(field, [min(0.999, max(0.001, q1)), min(0.999, max(0.002, q2))])
            surface = np.where(field <= c1, 0.17, np.where(field <= c2, 0.5, 0.83)) + 0.15 * (shade - 0.55)
            scale = [[0, "#5B6270"], [0.33, "#5B6270"], [0.34, "#B8C4D6"], [0.66, "#B8C4D6"],
                     [0.67, "#20242E"], [1, "#20242E"]]
        metal = preset == "Metallic"
        fig = go.Figure(go.Surface(
            x=x, y=y, z=z, surfacecolor=surface, colorscale=scale, cmin=0, cmax=1, showscale=False, hoverinfo="skip",
            lighting=dict(ambient=0.45, diffuse=0.85, specular=0.9 if metal else 0.08,
                          roughness=0.25 if metal else 0.9),
            lightposition=dict(x=2000, y=1000, z=1500)))
        base = {"Oblique": (1.35, 1.35, 0.8), "Top": (0.001, 0.001, 2.0), "Side": (2.0, 0.001, 0.001)}[view]
        eye = [v * 100 / zoom for v in base]
        radius, start, lift = float(np.hypot(eye[0], eye[1])), float(np.arctan2(eye[1], eye[0])), eye[2]
        if view == "Top":
            radius = lift * 0.6  # tilt so that rotation is visible
        frames = [go.Frame(layout=dict(scene_camera=dict(eye=dict(
            x=radius * float(np.cos(start + a)), y=radius * float(np.sin(start + a)), z=lift))))
            for a in np.linspace(0, 2 * np.pi, 90)]
        fig.frames = frames
        hidden = dict(visible=False)
        style_fig(fig, 560, scene=dict(xaxis=hidden, yaxis=hidden, zaxis=hidden, aspectmode="data",
                                       camera=dict(eye=dict(x=eye[0], y=eye[1], z=eye[2]))),
                  updatemenus=[dict(type="buttons", x=0, y=0, buttons=[
                      dict(label="Rotate", method="animate",
                           args=[None, dict(frame=dict(duration=60, redraw=True), fromcurrent=True)]),
                      dict(label="Stop", method="animate",
                           args=[[None], dict(mode="immediate", frame=dict(duration=0, redraw=False))])])])
        show(fig, f"mesh_{preset}_{view}_{zoom}_{shares}")
        st.caption(("Shape proportions from the measured JPL extent. " if extent else
                    "Generic irregular shape: no measured shape is available for this scenario. ")
                   + "Double-click resets the view.")


def scenario_comparison():
    title("Scenario Comparison", "Simulate several asteroids side by side and export a comparison report.")
    st.session_state.setdefault("n_scen", 3)
    defaults = [(100, 15.0, 2500), (300, 20.0, 3500), (500, 25.0, 5000), (200, 20.0, 3000),
                (800, 20.0, 3000), (1000, 25.0, 3000)]
    a, b, _ = st.columns([1, 1, 4])
    a.button("Add scenario", disabled=st.session_state["n_scen"] >= 6,
             on_click=lambda: st.session_state.update(n_scen=min(6, st.session_state["n_scen"] + 1)))
    b.button("Remove last", disabled=st.session_state["n_scen"] <= 2,
             on_click=lambda: st.session_state.update(n_scen=max(2, st.session_state["n_scen"] - 1)))
    base = current()
    saved = st.session_state.setdefault("scen_values", {})
    inputs = []
    cols = st.columns(3)
    for i in range(st.session_state["n_scen"]):
        letter = "ABCDEF"[i]
        keys = (f"s{i}_d", f"s{i}_v", f"s{i}_rho")
        # Restore values after visiting another screen, without changing the widget's identity.
        for key, value in zip(keys, saved.get(i, defaults[i])):
            st.session_state.setdefault(key, value)
        with cols[i % 3].container(border=True):
            st.markdown(f"**Scenario {letter}**")
            d = st.number_input("Diameter (m)", 1, 1_000_000, key=keys[0])
            v = st.number_input("Speed (km/s)", 11.0, 72.0, key=keys[1])
            rho = st.number_input("Density (kg/m³)", 500, 8000, key=keys[2])
        saved[i] = (d, v, rho)
        inputs.append(dict(base, name=f"Scenario {letter}", diameter=int(d), speed=float(v), density=int(rho)))
    st.caption(f"All use the current impact angle ({base['angle']}°) and target ({base['city']}). "
               "Results update as you type.")
    results = [run(s) for s in inputs]
    st.session_state["scenario_results"] = results

    st.subheader("Results")
    rows = scenario_table(results)
    table(rows[0], rows[1:])
    st.caption("Hypothetical scenarios have no collision probability, so likelihood is left unassessed.")

    names = [x["name"] for x in results]
    charts = [
        ("Impact energy (Mt, log)", [x["megatons"] for x in results], "{:,.0f}", True),
        ("Crater diameter (km)", [x["crater_km"] for x in results], "{:,.1f}", False),
        ("Estimated deaths", [x["deaths"] for x in results], "{:,.0f}", False),
        ("Asteroid mass (kg, log)", [x["mass"] for x in results], "{:.1e}", True),
        ("Assumed density (kg/m³)", [x["density"] for x in results], "{:,}", False),
    ]
    cols = st.columns(3)
    for i, (heading, values, fmt, log) in enumerate(charts):
        with cols[i % 3]:
            hbar(names, values, [fmt.format(v) for v in values], heading, f"cmp{i}", log=log)
    with cols[2]:
        st.markdown("**Risk level (severity)**")
        for x in results:
            sev = severity(x["megatons"])
            html(f"{x['name']}: {chip(sev, SEV_TONE[sev])}")

    st.subheader("Explanation")
    st.write(scenario_explanation(results))
    a, b = st.columns(2)
    a.download_button("Comparison report (PDF)", scenario_pdf(results), "scenario_comparison.pdf",
                      "application/pdf", type="primary")
    csv = pd.DataFrame(rows[1:], columns=rows[0]).to_csv(index=False)
    b.download_button("Results (CSV)", csv, "scenario_comparison.csv", "text/csv")


def defense():
    title("Deflection Simulator", "Can we move it in time? Test deflection methods against the warning you have.")
    left, right = st.columns([1, 2])
    with left:
        with st.expander("Change the asteroid"):
            options = list(presets())
            if st.session_state["preset"] not in options:
                st.session_state["preset"] = "Custom"
            st.selectbox("Preset scenario", options, key="preset", on_change=apply_preset)
            st.number_input("Diameter (m)", 1, 1_000_000, key="diameter")
            st.number_input("Density (kg/m³)", 500, 8000, key="density")
        st.slider("Years of warning", 0.0, 20.0, key="years", step=0.5)
        st.slider("Impactor spacecraft launched", 0, 200, key="ships")
        st.checkbox("Defense mode: apply my spacecraft to the map", key="defend")
    r = current()
    with left:
        stats([("Asteroid", r["name"], f"{r['diameter']:,} m · {r['mass']:.2e} kg · target {r['city']}")])
    with right:
        if r["years"] <= 0:
            st.error("No time left: the asteroid hits.")
        elif r["deflects"]:
            st.success("Your fleet is big enough: the asteroid would miss Earth.")
        else:
            st.warning(f"Your {r['ships']} spacecraft are not enough. You need about {r['ships_needed']:,} "
                       "DART-class spacecraft, or more years of warning.")
        none = r["years"] <= 0
        stats([("Push needed", "No time left" if none else f"{r['dv_needed']:.2e} m/s"),
               ("Push from your fleet", f"{r['dv_fleet']:.2e} m/s"),
               ("Spacecraft needed", "No time left" if none else f"{r['ships_needed']:,}")])
        cover = 0 if none else r["dv_fleet"] / r["dv_needed"]
        st.write(f"Fleet covers **{cover:.1%}** of the needed push.")
        bar(cover, "ok" if cover >= 1 else "warn")

    st.subheader("Why early warning matters")
    xs = [0.5 + 0.5 * i for i in range(40)]
    ys = [max(1, deflection(r["mass"], x, 0)[2]) for x in xs]
    c = pal()
    fig = go.Figure(go.Scatter(x=xs, y=ys, mode="lines", name="Spacecraft needed", line=dict(color=c["crit"], width=3),
                               hovertemplate="%{x} years of warning → %{y:,} spacecraft<extra></extra>"))
    if r["years"] > 0:
        fig.add_trace(go.Scatter(x=[r["years"]], y=[max(1, r["ships_needed"])], mode="markers",
                                 name="Your warning time", marker=dict(size=12, color=c["text"])))
    fig.add_hline(y=200, line_dash="dash", line_color=c["muted"], annotation_text="200 spacecraft (slider limit)")
    if r["ships"] > 0:
        fig.add_hline(y=r["ships"], line_dash="dot", line_color=c["acc"], annotation_text=f"your fleet: {r['ships']}",
                      annotation_position="bottom right")
    style_fig(fig, 380)
    fig.update_yaxes(type="log", title="Spacecraft needed (log)")
    fig.update_xaxes(title="Years of warning")
    show(fig, "warning")

    st.subheader("Compare deflection methods")
    rows = compare_methods(r["mass"], r["diameter"], r["years"])
    if rows is None:
        st.info("Set at least 0.5 years of warning to compare methods.")
    else:
        table(["Method", "Push per unit (m/s)", "Units needed", "Realistic?"],
              [[x["method"], f"{x['push']:.2e}", f"{x['units']:,} {x['unit']}",
                Raw(chip("Yes", "ok") if x["realistic"] else chip(f"No · limit about {x['limit']}", "crit"))]
               for x in rows])
    st.caption("Rough assumptions: 20,000 kg gravity tractor hovering one diameter away for the whole warning time; "
               "1 Mt nuclear device with 1 % of its energy pushing rock off at 1 km/s. Not engineering guidance.")


def composition_analyzer():
    title("Composition Analyzer", "Estimate how material makeup shapes physical properties and impact behaviour.")
    r = current()
    context_line(r)
    best_default = next(iter(density_scores(r["density"])))
    left, right = st.columns([1, 2])
    with left:
        name = synced(st.text_input, "Asteroid name", "ca_name", r["name"])
        d = synced(st.number_input, "Diameter (m)", "ca_d", int(r["diameter"]), 1, 1_000_000)
        rho = synced(st.number_input, "Estimated density (kg/m³)", "ca_rho", int(r["density"]), 500, 8000)
        categories = list(MATERIAL)
        category = synced(st.selectbox, "Composition category", "ca_cat", best_default, categories)
        porosity = st.number_input("Porosity, optional (%, 0 = unknown)", 0, 90, 0)
        confidence = st.selectbox("Confidence of composition data",
                                  ["High: in-situ or sample data", "Medium: spectra only", "Low: assumed from class"], index=2)
        speed = synced(st.number_input, "Speed (km/s)", "ca_speed", float(r["speed"]), 11.0, 72.0)
        angle = synced(st.number_input, "Impact angle (°)", "ca_angle", int(r["angle"]), 5, 90)
    mass = simulate(d, speed, angle, rho)[0]
    level = confidence.split(":")[0]
    with right:
        st.subheader(f"Results · {name}")
        html(chip(f"Data confidence: {level}", {"High": "ok", "Medium": "warn", "Low": "crit"}[level]))
        rows = [
            ["Composition", category, Raw(chip("Input", "acc2"))],
            ["Estimated density", f"{rho:,} kg/m³", Raw(chip("Input", "acc2"))],
            ["Estimated mass", f"{mass:.2e} kg", Raw(chip("Calculated", "acc"))],
            ["Material category", MATERIAL[category], Raw(chip("Assumption", "warn"))],
        ]
        if porosity:
            rows += [["Porosity", f"≈ {porosity} %", Raw(chip("Input", "acc2"))],
                     ["Implied grain density", f"{rho / (1 - porosity / 100):,.0f} kg/m³", Raw(chip("Calculated", "acc"))]]
        else:
            rows.append(["Porosity", "Not provided", Raw(chip("Unknown", "muted"))])
        table(["Property", "Result", "Source"], rows)
        c = pal()
        fig = go.Figure()
        for (cls, (lo, hi)), tone in zip(RANGES.items(), ["acc2", "warn", "ok", "acc"]):
            fig.add_trace(go.Bar(y=[cls], x=[hi - lo], base=[lo], orientation="h", marker_color=c[tone],
                                 hovertext=f"{lo:,}–{hi:,} kg/m³", showlegend=False))
        fig.add_vline(x=rho, line_dash="dash", line_color=c["crit"], annotation_text=f"{rho:,}")
        style_fig(fig, 260, title="Typical bulk density by class (approximate ranges)", barmode="overlay")
        fig.update_xaxes(range=[0, 8000], title="kg/m³")
        show(fig, "ranges")
        scores = density_scores(rho)
        stats([(cls, f"{share:.0%}", "share from density only") for cls, share in list(scores.items())[:3]])
        best = next(iter(scores))
        if category in RANGES and best != category:
            st.warning(f"Density alone points to {best}, not the chosen {category} class.")
        st.caption("These shares are a simple density heuristic, not a trained model or an identification.")
        st.button("Refine with spectral analysis", on_click=go_to, args=("Spectral Analyzer",))

    st.subheader("Composition-based impact behaviour")
    rows = behaviour(d, speed, angle, [("Your density", rho), ("Typical stony", 2500), ("Iron-like", 7800)])
    table(["Assumed composition", "Density", "Mass", "Energy", "Crater", "Light-damage radius"],
          [[x["label"], f"{x['density']:,}", f"{x['mass']:.2e} kg", f"{x['megatons']:,.0f} Mt",
            "airburst" if x["airburst"] else f"{x['crater_km']:.1f} km", f"{x['radii']['Light damage']:.0f} km"]
           for x in rows])
    stats([("Density → mass and energy", "Linear", "at fixed size and speed"),
           ("Density → crater", "Cube root", "so it grows more slowly"),
           ("Porosity", "Not modelled", "porous bodies absorb energy; only the grain density is derived")])


DEMO_SPECTRA = ["S-type-like (olivine–pyroxene)", "C-type-like (featureless, neutral)", "V-type-like (deep pyroxene)"]


def demo_spectrum(kind):
    """Synthetic reflectance spectra to try the analyzer with. They are made up, not measurements."""
    w = np.round(np.arange(0.45, 2.451, 0.01), 3)

    def gauss(mu, sigma):
        return np.exp(-0.5 * ((w - mu) / sigma) ** 2)
    if kind.startswith("S"):
        y = 0.80 + 0.12 * (w - 0.45) - 0.22 * gauss(0.95, 0.11) - 0.07 * gauss(1.95, 0.20)
    elif kind.startswith("C"):
        y = 0.96 + 0.015 * (w - 0.45) - 0.02 * gauss(0.70, 0.04)
    else:
        y = 0.75 + 0.10 * (w - 0.45) - 0.40 * gauss(0.92, 0.07) - 0.30 * gauss(1.95, 0.22)
    return pd.DataFrame({"wavelength_um": w, "reflectance": np.round(y, 4)})


def spectral_analyzer():
    title("Spectral Analyzer", "Measure absorption bands in a reflectance spectrum and estimate a class.")
    left, right = st.columns([2, 1])
    with right:
        upload = st.file_uploader("Upload a spectrum CSV (wavelength_um, reflectance)", type="csv")
        tmpl_file = st.file_uploader("Optional: class templates CSV (wavelength_um + one column per class)", type="csv",
                                     key="tmpl")
        demo = st.selectbox("…or try a built-in synthetic spectrum", ["None"] + DEMO_SPECTRA, key="demo_spec",
                            help="Made-up example data so you can test every feature without a file.")
        if demo != "None":
            st.download_button("Download this demo as CSV", demo_spectrum(demo).to_csv(index=False),
                               "demo_spectrum.csv", "text/csv")
    if upload is None and demo == "None":
        st.info("Upload a measured spectrum, or pick a synthetic demo on the right, to start. The analysis measures "
                "band centres, depths and the band-area ratio from your data. Published spectra are available from the "
                "MIT-Hawaii NEO Spectroscopic Survey, SMASS and NASA's PDS Small Bodies Node; Bus–DeMeo class templates "
                "can be loaded as the optional template CSV to compute similarity scores.")
        st.session_state.pop("spectrum", None)
        return
    source_name = upload.name if upload is not None else f"Synthetic demo: {demo}"
    try:
        df = prepare(pd.read_csv(upload) if upload is not None else demo_spectrum(demo))
    except Exception as exc:
        st.error(f"Could not read the spectrum: {exc}")
        return
    refs = {}
    if tmpl_file is not None:
        try:
            refs = parse_templates(pd.read_csv(tmpl_file))
        except Exception as exc:
            st.error(f"Could not read the templates: {exc}")
    with right:
        if refs:
            picked = st.multiselect("Templates to compare", list(refs), default=list(refs))
            refs = {k: refs[k] for k in picked}
    metrics = band_metrics(df)
    label, why = classify(metrics)
    scores = similarity(df, refs) if refs else {}
    c = pal()
    with left:
        fig = go.Figure()
        palette = [c["acc2"], c["warn"], c["acc"], c["ok"], c["crit"], c["muted"]]
        for i, (name, (x, y)) in enumerate(refs.items()):
            fig.add_trace(go.Scatter(x=x, y=y, mode="lines", name=f"{name} template",
                                     line=dict(color=palette[i % len(palette)], dash="dash")))
        fig.add_trace(go.Scatter(x=df["wavelength_um"], y=df["reflectance"], mode="lines+markers",
                                 name=source_name, line=dict(color=c["text"], width=3)))
        for key, colour in (("band1_center", c["warn"]), ("band2_center", c["acc"])):
            if key in metrics:
                fig.add_vline(x=metrics[key], line_dash="dot", line_color=colour,
                              annotation_text=f"{metrics[key]:.2f} µm")
        for x0, x1 in [(0.65, 0.75), (0.8, 1.2), (1.8, 2.1)]:
            fig.add_vrect(x0=x0, x1=x1, opacity=0.12, line_width=0, fillcolor=c["acc2"])
        style_fig(fig, 440, legend=dict(orientation="h", y=-0.2))
        fig.update_xaxes(title="Wavelength (µm)")
        fig.update_yaxes(title="Reflectance (normalized at 0.55 µm)")
        show(fig, "spectrum")
    with right:
        st.subheader("Result")
        stats([("Class indicator", label, why)])
        rows = []
        for key, name, fmt in [("band1_center", "Band I centre", "{:.3f} µm"), ("band1_depth", "Band I depth", "{:.1%}"),
                               ("band2_center", "Band II centre", "{:.3f} µm"), ("band2_depth", "Band II depth", "{:.1%}"),
                               ("bar", "Band-area ratio (II / I)", "{:.2f}")]:
            rows.append([name, fmt.format(metrics[key]) if key in metrics else "not covered"])
        rows.append(["Spectral slope", f"{metrics['slope']:.2f} per µm ({metrics['slope_range']})"
                     if "slope" in metrics else "not covered"])
        table(["Measurement", "Value"], rows)
        if scores:
            st.markdown("**Template similarity**")
            for name, score in scores.items():
                st.write(f"{name}: **{score:.2f}**")
                bar(score)
            values = list(scores.values())
            if len(values) > 1 and values[0] - values[1] < 0.08:
                st.warning("The two best template matches are close: the classification is uncertain.")
        st.markdown("**Absorption features**")
        for line in features(df):
            st.write("• " + line)
    st.session_state["spectrum"] = {"source": source_name, "scores": scores, "label": label, "why": why,
                                    "metrics": metrics}
    st.caption("The class indicator is a rule of thumb on measured band parameters, not a Bus–DeMeo classification. "
               "Similarity scores are not probabilities.")


def composition_lab():
    title("Composition Impact Lab", "Same asteroid, different material assumptions.")
    mode = st.radio("Comparison mode", ["A · Manual comparison", "B · Assisted comparison"], horizontal=True)
    cur = current()
    left, right = st.columns([1, 2])
    with left:
        d = synced(st.number_input, "Diameter (m)", "lab_d", int(cur["diameter"]), 1, 1_000_000)
        v = synced(st.number_input, "Speed (km/s)", "lab_v", float(cur["speed"]), 11.0, 72.0)
        angle = synced(st.number_input, "Impact angle (°)", "lab_angle", int(cur["angle"]), 5, 90)
        if mode.startswith("A"):
            labels = [f"{k} · {x:,} kg/m³" for k, x in LAB_CHOICES.items()]
            first = st.selectbox("Scenario A", labels, index=0)
            second = st.selectbox("Scenario B", labels, index=2)
            cases = [(s.split(" ·")[0], LAB_CHOICES[s.split(" ·")[0]]) for s in (first, second)]
        else:
            observed = synced(st.number_input, "Observed or best-estimate density (kg/m³)", "lab_obs",
                              int(cur["density"]), 500, 8000)
            source = st.selectbox("Where does it come from?", ["Measured", "Assumed"])
            cases = [(f"Observed class ({source.lower()})", observed), ("Typical stony (assumed)", 2500),
                     ("Iron-like (assumed)", 7800)]
    rows = behaviour(d, v, angle, cases)
    base = rows[0]
    with right:
        def ratio(x, y):
            return f"{x / y:.1f}×" if y else "n/a"
        spec = [("Density", "density", "{:,}"), ("Mass", "mass", "{:.2e} kg"),
                ("Impact energy", "megatons", "{:,.0f} Mt"), ("Crater", "crater_km", "{:.1f} km")]
        body = [[label] + [fmt.format(x[key]) for x in rows] + [ratio(rows[-1][key], base[key])]
                for label, key, fmt in spec]
        light = [x["radii"]["Light damage"] for x in rows]
        body.append(["Light-damage radius"] + [f"{x:.1f} km" for x in light] + [ratio(light[-1], light[0])])
        table(["Quantity"] + [x["label"] for x in rows] + ["Last vs first"], body)
        stats([("Mass difference", ratio(rows[-1]["mass"], base["mass"])),
               ("Energy difference", ratio(rows[-1]["megatons"], base["megatons"])),
               ("Crater difference", ratio(rows[-1]["crater_km"], base["crater_km"]))])

    st.subheader("Damage zones, same scale")
    c = pal()
    limit = max(x["radii"]["Light damage"] for x in rows) * 1.1
    for i, (col, x) in enumerate(zip(st.columns(len(rows)), rows)):
        fig = go.Figure()
        for zone, tone, opacity in [("Light damage", "warn", 0.12), ("Heavy damage", "warn", 0.3),
                                    ("Total destruction", "crit", 0.5)]:
            rad = x["radii"][zone]
            fig.add_shape(type="circle", x0=-rad, y0=-rad, x1=rad, y1=rad, line_color=c[tone],
                          fillcolor=c[tone], opacity=opacity)
        style_fig(fig, 330, title=x["label"])
        fig.update_xaxes(range=[-limit, limit], title="km")
        fig.update_yaxes(range=[-limit, limit], scaleanchor="x")
        with col:
            show(fig, f"rings{i}")
            st.caption(" · ".join(f"{z} {x['radii'][z]:.1f} km" for z in ZONES))
    st.subheader("Scientific explanation")
    st.write(f"With size and speed fixed, denser material means more mass, so energy rises in direct proportion "
             f"({rows[-1]['megatons'] / base['megatons']:.1f}× here). Crater width scales with the cube root of "
             "density, and damage radius with the cube root of energy.")
    st.caption("Not modelled: porosity, material strength, fragmentation. The airburst rule uses size and density only.")


def explainable_ai():
    title("Explainable AI Risk Analysis", "Not just a risk label: see which factors drive it and how sure we are.")
    r = current()
    sentry, s_err = get_sentry()
    by_des = {o["des"]: o for o in sentry or []}
    feed = sorted(st.session_state["nasa"], key=lambda a: -energy_mt(a["diameter"], a["v_hit"], 45, 3000))[:15]
    listed = [o for o in sentry or [] if o["diameter"]][:15]
    options = [f"Current scenario: {r['name']}"] + [f"NASA: {a['name']}" for a in feed] + \
              [f"Sentry: {o['name']}" for o in listed]
    if st.session_state.get("xai_choice") not in options:
        st.session_state["xai_choice"] = options[0]
    choice = st.selectbox("Asteroid", options, key="xai_choice")
    if s_err:
        st.warning(f"JPL Sentry could not be reached ({s_err}); impact probabilities are unavailable.")

    d_range, match, note = None, None, ""
    if choice.startswith("Current scenario"):
        a = dict(name=r["name"], diameter=r["diameter"], speed=r["speed"], angle=r["angle"], density=r["density"],
                 probability=r.get("probability"))
        note = ("" if a["probability"] else
                "No impact probability: this is a hypothetical scenario or the object is not on JPL Sentry.")
    elif choice.startswith("NASA: "):
        n = feed[options.index(choice) - 1]
        match = match_sentry(n["name"], by_des)
        a = dict(name=n["name"], diameter=n["diameter"], speed=n["v_hit"], angle=45, density=3000,
                 probability=match["ip"] if match else None)
        d_range = (n["dmin"], n["dmax"])
        note = ("Listed on JPL Sentry." if match else
                "Not on the JPL Sentry list, which means JPL currently finds no possible impact for it.") if sentry else ""
    else:
        match = listed[options.index(choice) - 1 - len(feed)]
        a = dict(name=match["name"], diameter=match["diameter"], speed=impact_speed(match["v_inf"]) if match["v_inf"] else 20.0,
                 angle=45, density=3000, probability=match["ip"])
        note = f"Diameter: {match['diameter_src']}. " + ("" if match["v_inf"] else "Speed assumed: 20 km/s. ")
    prob = st.number_input("Impact probability (0 = unknown). Filled from JPL Sentry when the object is listed.",
                           0.0, 1.0, float(a["probability"] or 0.0), step=1e-6, format="%.2e", key=f"prob_{choice}")
    probability = prob or None
    st.session_state["probability"] = (choice, probability)
    if note:
        st.caption(note + " Density is assumed at 3,000 kg/m³." if not choice.startswith("Current") else note)

    mt = energy_mt(a["diameter"], a["speed"], a["angle"], a["density"])
    sev, like = severity(mt), likelihood(probability)
    items = [("Estimated diameter", f"{a['diameter']:,} m"), ("Impact speed", f"{a['speed']} km/s"),
             ("Density", f"{a['density']:,} kg/m³"),
             ("Impact probability", f"1 in {1 / probability:,.0f}" if probability else "Unknown")]
    stats(items)
    if match and match.get("ps_cum") is not None:
        stats([("Palermo scale (cumulative)", f"{match['ps_cum']:+.2f}", "JPL Sentry"),
               ("Torino scale (max)", f"{match['ts_max']:.0f}" if match["ts_max"] is not None else "—", "JPL Sentry"),
               ("Possible impact years", match["years"], "JPL Sentry")])

    def bands(items, active):
        return "".join(f'<div class="stat" style="{"border:2px solid " + pal()["acc"] if n == active else "opacity:.55"}">'
                       f'<div class="v">{n}</div><div class="k">{rng}</div></div>' for n, rng, _ in items)
    left, right = st.columns(2)
    with left:
        st.subheader("Impact severity")
        html(chip(sev, SEV_TONE[sev]) + f" about {mt:,.0f} Mt if it hit")
        html(f'<div class="grid">{bands(SEVERITY, sev)}</div>')
    with right:
        st.subheader("Collision likelihood")
        html(chip(like, "acc"))
        html(f'<div class="grid">{bands(LIKELIHOOD, like)}</div>')
    st.caption("Severity is not probability. They are never merged into one score. "
               "Band thresholds are a proposed model and should be reviewed.")

    left, right = st.columns([2, 1])
    with left:
        st.subheader("What drives the severity?")
        parts = attribution(a["diameter"], a["speed"], a["density"])
        c = pal()
        fig = go.Figure(go.Bar(
            x=list(parts.values()), y=list(parts), orientation="h",
            marker_color=[c["acc2"] if k.startswith("Total") else c["acc"] if v >= 0 else c["warn"]
                          for k, v in parts.items()],
            text=[f"{v:+.2f} · ×{10 ** v:.2f}" for v in parts.values()], textposition="auto"))
        style_fig(fig, 300, title="Change in log10(energy) vs reference")
        fig.update_yaxes(autorange="reversed")
        show(fig, "attribution")
        st.caption("Reference: 300 m, 3,000 kg/m³, 17 km/s. Energy is a product of these factors, so the "
                   "contributions add up exactly.")
    with right:
        st.subheader("How sure are we?")
        for u in uncertainty(a["diameter"], a["speed"], a["angle"], a["density"], d_range):
            low, high = u["bands"]
            stats([(u["label"], f"{u['low']:,.0f} – {u['high']:,.0f} Mt",
                    f"Stays {low}" if low == high else f"Ranges from {low} to {high}")])
    left, right = st.columns(2)
    with left:
        st.subheader("Explanation")
        st.write(explain(a["diameter"], a["speed"], a["angle"], a["density"], probability))
    with right:
        st.subheader("Recommendations")
        recs = []
        if probability is None:
            recs.append("**Check for an impact probability** from JPL Sentry or ESA NEOCC; none is known here.")
        elif probability >= 1e-2:
            recs.append(f"**Treat as a priority target**: probability {probability:.1e} is high enough to need "
                        "follow-up observations and planning.")
        else:
            recs.append(f"**Keep monitoring**: probability {probability:.1e} is low, and it can rise or fall "
                        "as new observations narrow the orbit.")
        if sev in ("High", "Extreme"):
            recs.append(f"**Severity is {sev}**: even a small probability matters, so refine the size and density.")
        else:
            recs.append(f"**Severity is {sev}**: damage would be limited, but local effects still matter.")
        recs.append("**Run further simulations** over density and impact angle on the Impact Physics screen.")
        recs.append("**Compare independent estimates** (Impact Earth, ESA NEOCC risk list).")
        st.markdown("\n".join(f"{i}. {t}" for i, t in enumerate(recs, 1)))


PUBLISHED = {  # name: (text quoted in the original app, low Mt, high Mt)
    "Chelyabinsk 2013 (small)": ("about 0.4–0.5 Mt (NASA)", 0.4, 0.5),
    "Tunguska 1908 (medium)": ("about 3–15 Mt (estimates vary)", 3, 15),
    "Dinosaur killer (huge)": ("about 100,000,000 Mt (Chicxulub)", 1e8, 1e8),
}


def scientific_reports():
    title("Scientific Reports", "Build a PDF that separates observed, calculated, predicted and assumed values.")
    r = current()
    context_line(r)
    left, right = st.columns([1, 2])
    results = st.session_state.get("scenario_results")
    spectrum = st.session_state.get("spectrum")
    with left:
        subjects = ["Current simulation"] + (["Scenario comparison"] if results else [])
        subject = st.selectbox("Subject", subjects)
        st.markdown("**Report contents**")
        chosen = [name for i, name in enumerate(SECTIONS, 1)
                  if st.checkbox(f"{i} · {name}", True, key=f"sec{i}", disabled=subject != subjects[0])]
        st.markdown("**Information labels**")
        for label, tone, note in [("Observed", "ok", "Measured by instruments"),
                                  ("Calculated", "acc", "Computed by a stated formula"),
                                  ("AI prediction", "acc2", "Model output, with confidence"),
                                  ("Hypothetical", "warn", "A scenario assumption")]:
            html(f"{chip(label, tone)} <span class='t-muted'>{note}</span>")
    with right:
        st.subheader("Preview")
        st.markdown(f"#### {r['name']}: {r['city']}")
        st.write(f"A {r['diameter']:,} m asteroid at {r['speed']} km/s would release about {r['megatons']:,.0f} Mt "
                 f"and an estimated {r['deaths']:,.0f} deaths (assumed fatality rates).")
        table(["Property", "Value", "Basis"], [
            ["Diameter", f"{r['diameter']:,} m", Raw(chip("Hypothetical", "warn"))],
            ["Density", f"{r['density']:,} kg/m³", Raw(chip("Hypothetical", "warn"))],
            ["Mass", f"{r['mass']:.2e} kg", Raw(chip("Calculated", "acc"))],
            ["Energy", f"{r['megatons']:,.1f} Mt", Raw(chip("Calculated", "acc"))],
            ["Crater", crater_text(r), Raw(chip("Calculated", "acc"))],
            ["Light-damage radius", f"{r['radii']['Light damage']:,.1f} km", Raw(chip("Calculated", "acc"))]])
        st.subheader("Export")
        if subject == subjects[0]:
            if chosen:
                choice, probability = st.session_state.get("probability", ("", None))
                pdf = full_report(r, chosen, results, spectrum,
                                  r.get("probability") or (probability if choice.startswith("Current scenario") else None))
                st.download_button("Download PDF report", pdf, "astrax_report.pdf", "application/pdf", type="primary")
            else:
                st.warning("Select at least one section.")
        else:
            st.download_button("Download PDF report", scenario_pdf(results), "scenario_comparison.pdf",
                               "application/pdf", type="primary")
        flat = {k: v for k, v in r.items() if k not in ("radii", "people")}
        for zone in ZONES:
            flat[f"{zone} radius km"] = r["radii"][zone]
            flat[f"{zone} people"] = r["people"][zone]
        st.download_button("Download CSV data", pd.DataFrame([flat]).to_csv(index=False), "astrax_data.csv", "text/csv")
        st.download_button("Download simulation results (JSON)", results_json(r), "astrax_results.json",
                           "application/json")


def validation_center():
    title("Validation Center", "Check the model against published estimates, and see where it is weakest.")
    st.link_button("Open Impact Earth to compare", "https://impact.ese.ic.ac.uk/ImpactEarth/")
    rows, points = [], []
    for name, (text, low, high) in PUBLISHED.items():
        d, v, a, rho = PRESETS[name]
        _, _, mt, radii, crater, air = simulate(d, v, a, rho)
        mid = math.sqrt(low * high)
        if low <= mt <= high:
            verdict = Raw(chip("Inside range", "ok"))
        elif 0.5 <= mt / mid <= 2:
            verdict = Raw(chip(f"Same order · {mt / mid:.2f}×", "acc"))
        else:
            verdict = Raw(chip(f"{'Below' if mt < low else 'Above'} range · {mt / mid:.2f}×", "warn"))
        rows.append([name, f"{mt:,.2f} Mt", text, verdict, "airburst" if air else f"{crater:,.1f} km",
                     f"{radii['Light damage']:,.1f} km"])
        points.append((name, mt, low, high))
    st.subheader("Our results versus published estimates")
    table(["Scenario", "Our energy", "Published estimate", "Ours vs published", "Our crater", "Light-damage radius"], rows)

    left, right = st.columns([2, 1])
    with left:
        c = pal()
        fig = go.Figure()
        for name, mt, low, high in points:
            fig.add_trace(go.Scatter(x=[low, high], y=[name, name], mode="lines+markers", showlegend=False,
                                     line=dict(color=c["ok"], width=12), marker=dict(color=c["ok"], size=10)))
            fig.add_trace(go.Scatter(x=[mt], y=[name], mode="markers", showlegend=False,
                                     marker=dict(color=c["text"], size=13)))
        style_fig(fig, 300, title="Green: published · white/dark dot: this model")
        fig.update_xaxes(type="log", title="Impact energy (Mt TNT)")
        show(fig, "validation")
    with right:
        st.subheader("What the gap tells us")
        d, v, a, rho = PRESETS["Chelyabinsk 2013 (small)"]
        mt = simulate(d, v, a, rho)[2]
        full = mt * math.sin(math.radians(a))
        st.write(f"Energy is the full kinetic energy ½mv², independent of the angle. Chelyabinsk comes out at "
                 f"**{mt:.2f} Mt** against about 0.4–0.5 Mt published. An earlier version also multiplied by "
                 f"sin(impact angle); for Chelyabinsk's shallow {a}° path that would give {full:.2f} Mt, well below "
                 "the published range, so the factor was removed.")
    st.subheader("Cross-check against live JPL Sentry values")
    sentry, s_err = get_sentry()
    top = [o for o in sentry or [] if o["ip"]][:15]
    if not top:
        st.warning(f"JPL Sentry could not be reached ({s_err or 'no data'}), so this check is unavailable.")
    else:
        pick = st.selectbox("Sentry object", [o["name"] for o in top])
        obj = next(o for o in top if o["name"] == pick)
        try:
            det = parse_sentry_object(_get(SSD + "/sentry.api", (("des", obj["des"]),)))
        except Exception as exc:
            det = None
            st.warning(f"Could not load the Sentry record ({type(exc).__name__}).")
        if det and det["mass"] and det["v_imp"] and det["energy_mt"]:
            ours = 0.5 * det["mass"] * (det["v_imp"] * 1000) ** 2 / TNT_J_PER_MT
            density = det["mass"] / ((4 / 3) * math.pi * (det["diameter"] / 2) ** 3) if det["diameter"] else None
            stats([("JPL Sentry energy", f"{det['energy_mt']:,.2f} Mt", f"mass {det['mass']:.2e} kg, {det['v_imp']} km/s"),
                   ("This model, same mass and speed", f"{ours:,.2f} Mt", "½mv² / 4.184e15 J per Mt"),
                   ("Ratio", f"{ours / det['energy_mt']:.3f}", "1.000 means exact agreement"),
                   ("Density implied by Sentry", f"{density:,.0f} kg/m³" if density else "—", "mass and diameter")])
            if det["diameter"]:
                ours_d = simulate(det["diameter"], det["v_imp"], 45, density)[2] if density else None
                if ours_d:
                    st.caption(f"Running the full simulator from diameter {det['diameter']:,} m, {det['v_imp']} km/s and "
                               f"that density gives {ours_d:,.2f} Mt.")
        elif det:
            st.info("Sentry does not publish mass, speed and energy for this object.")
    stats([("Impact energy", "Compared", "three events above and live Sentry values"),
           ("Damage radii", "Not yet compared", "cube-root blast scaling from nuclear data"),
           ("Crater size", "Partly", "Chicxulub is roughly 150–180 km, well above this model"),
           ("Impact frequency", "Literature fit", "Brown et al., 2002"),
           ("Casualties", "Assumed", "90 / 50 / 5 % and a uniform city with thin surroundings; not validated"),
           ("Deflection", "Simplified", "momentum factor 3.6 assumed")])


# ============================================================================
# Shared asteroid dataset (both experiences read from here)
# ============================================================================
# Approximate reference values for offline use. "speed" is a hypothetical impact speed
# used only by the simulators. A live JPL "Look up" adds a separate, sourced record.
CATALOG = {
    "99942 Apophis": dict(
        query="99942", diameter=340, density=3200, speed=12.6, taxonomy="Sq", colour="Silicate",
        what="A rocky near-Earth asteroid discovered in 2004.",
        size="About 340 metres across, roughly the height of the Eiffel Tower.",
        where="It orbits the Sun close to Earth's orbit. On 13 April 2029 it will pass safely, "
              "about 32,000 km above Earth's surface.",
        made="Mostly stony silicate rock mixed with some metal.",
        why="Such a close pass by an object this large is rare, so scientists can watch how Earth's gravity affects it."),
    "101955 Bennu": dict(
        query="101955", diameter=490, density=1190, speed=12.7, taxonomy="B", colour="Carbonaceous",
        what="A dark, loosely packed 'rubble pile' near-Earth asteroid.",
        size="About 490 metres across.",
        where="It orbits the Sun near Earth's orbit.",
        made="Carbon-rich rock and minerals that contain water.",
        why="NASA's OSIRIS-REx brought a sample to Earth in 2023, which helps us study the early Solar System."),
    "162173 Ryugu": dict(
        query="162173", diameter=900, density=1190, speed=12.0, taxonomy="C", colour="Carbonaceous",
        what="A spinning-top shaped, carbon-rich near-Earth asteroid.",
        size="About 900 metres across.",
        where="It orbits the Sun, crossing the region around Earth's orbit.",
        made="Very dark, porous, carbon-rich rock.",
        why="Japan's Hayabusa2 returned samples in 2020."),
    "65803 Didymos": dict(
        query="65803", diameter=780, density=2400, speed=13.0, taxonomy="S", colour="Silicate",
        what="A near-Earth asteroid with a small moon called Dimorphos.",
        size="Didymos is about 780 metres across; Dimorphos about 150 metres.",
        where="It orbits the Sun between the distance of Earth and a little beyond Mars.",
        made="Stony rock, loosely held together.",
        why="In 2022 NASA's DART spacecraft hit Dimorphos and changed its orbit: the first deflection test."),
    "433 Eros": dict(
        query="433", diameter=16800, density=2670, speed=17.0, taxonomy="S", colour="Silicate",
        what="A large, elongated near-Earth asteroid.",
        size="About 34 × 11 × 11 km (around 17 km on average).",
        where="Its orbit comes close to Earth's from outside but does not cross it today.",
        made="Stony silicate rock.",
        why="NEAR Shoemaker orbited it and landed on it in 2001."),
    "16 Psyche": dict(
        query="16", diameter=222000, density=3900, speed=20.0, taxonomy="M", colour="Metallic",
        what="A large metal-rich asteroid in the main belt.",
        size="Roughly 220 km across.",
        where="Between Mars and Jupiter. It is not a threat to Earth.",
        made="A mix of metal and rock.",
        why="NASA's Psyche mission, launched in 2023, is travelling there to learn how planet cores may form."),
}

GLOSSARY = {
    "Asteroid": "A rocky or metallic object that orbits the Sun and is much smaller than a planet.",
    "Near-Earth object (NEO)": "An asteroid or comet whose path brings it fairly close to Earth's orbit.",
    "Orbit": "The path an object follows around another, such as an asteroid around the Sun.",
    "Close approach": "A moment when an object passes near Earth. Passing near is not the same as hitting.",
    "Astronomical unit (AU)": "The average Earth-Sun distance, about 150 million km.",
    "Lunar distance (LD)": "The average Earth-Moon distance, about 384,400 km.",
    "Density": "How much mass is packed into a given volume. Metal is denser than rock.",
    "Kinetic energy": "The energy of movement. Doubling the speed gives four times the energy.",
    "Megaton (Mt)": "A unit of explosive energy: the energy of one million tonnes of TNT.",
    "Airburst": "When an object explodes in the air before reaching the ground.",
    "Crater": "The bowl-shaped hole left by an impact.",
    "Spectrum": "Light split into its colours. Dips in it hint at which minerals are present.",
    "Albedo": "How much sunlight a surface reflects. Dark asteroids have low albedo.",
    "Eccentricity": "How stretched an orbit is. 0 is a circle; close to 1 is a long oval.",
    "Inclination": "How tilted an orbit is compared with Earth's orbit.",
    "Deflection": "Nudging an asteroid early so that it misses Earth.",
    "Torino scale": "A 0 to 10 public scale of impact hazard. 0 means no unusual hazard.",
    "Meteorite": "A piece of space rock that survives the fall and reaches the ground.",
}

LESSONS = [
    ("What is an asteroid?", "Asteroids are leftovers from the formation of the Solar System about 4.6 billion "
     "years ago. Most circle the Sun between Mars and Jupiter."),
    ("Three common types", "C-type asteroids are dark and carbon-rich. S-type are stony. M-type are thought to "
     "contain a lot of metal."),
    ("How do we find them?", "Telescopes photograph the same patch of sky several times. Anything that moves "
     "against the background stars may be an asteroid."),
    ("Are they dangerous?", "Small pieces burn up often. Large impacts are very rare. Astronomers track objects "
     "so that any threat can be found early."),
    ("Can we protect Earth?", "Yes, in principle, if we have enough warning. NASA's DART test in 2022 showed "
     "that a spacecraft can change an asteroid moon's orbit."),
]

QUIZ = [
    ("Where are most asteroids found?", ["Between Mars and Jupiter", "Between Earth and the Moon", "Beyond Neptune"],
     0, "Most are in the main belt between Mars and Jupiter."),
    ("What did NASA's DART mission do?", ["Brought back a sample", "Hit a small asteroid moon to change its orbit",
     "Landed people on an asteroid"], 1, "DART struck Dimorphos in 2022."),
    ("If an asteroid's speed doubles, its energy becomes…", ["Twice as large", "Four times as large", "The same"], 1,
     "Kinetic energy grows with the square of speed."),
    ("What is an airburst?", ["A launch from Earth", "A solar storm", "An explosion in the air before reaching the ground"],
     2, "Chelyabinsk in 2013 is an example."),
    ("Does a close approach mean an asteroid will hit?", ["Yes", "No", "Always within a year"], 1,
     "A close approach is a pass nearby, not an impact."),
    ("Which sample did OSIRIS-REx return to Earth from?", ["Bennu", "Psyche", "Eros"], 0,
     "The Bennu sample arrived in 2023."),
]


def use_asteroid(name):
    """Make a catalogue asteroid the shared scenario for both experiences."""
    a, s = CATALOG[name], st.session_state
    existing = s["loaded"].get(name)
    if not existing:
        note = "ASTRA-X built-in reference value (approximate)"
        s["loaded"][name] = dict(name=name, diameter=a["diameter"], density=a["density"], speed=a["speed"],
                                 diameter_src=note, density_src=note, speed_src="hypothetical assumption",
                                 probability=None, extent=None, rot_per=None)
    s.update(pick=name, preset=f"Real: {name}", orbit_query=a["query"])
    apply_preset()


def switch(mode, page=None, asteroid=None):
    s = st.session_state
    if asteroid:
        use_asteroid(asteroid)
    s["mode"] = mode
    if page:
        s["page" if mode == "research" else "ppage"] = page


def explore(name):
    st.session_state["explored"].add(name)
    use_asteroid(name)


# ============================================================================
# Landing page
# ============================================================================
HERO_CSS = """
.hero {position:relative;overflow:hidden;border-radius:20px;padding:60px 28px;text-align:center;margin-bottom:22px;
  box-shadow:0 12px 32px rgba(31,94,255,.25);
  background:radial-gradient(circle at 14% 24%,#fff 0 1.5px,transparent 2.5px),
  radial-gradient(circle at 80% 20%,#fff 0 1.5px,transparent 2.5px),
  radial-gradient(circle at 56% 78%,#fff 0 1.5px,transparent 2.5px),
  radial-gradient(circle at 34% 62%,#cfe3ff 0 1px,transparent 2px),
  linear-gradient(120deg,#0B2A6F,#1F5EFF 62%,#2BA3C7)}
.hero h1 {font-size:54px;font-weight:700;letter-spacing:2px;margin:0;color:#fff!important;position:relative;z-index:2}
.hero p {color:#EAF2FF!important;font-size:18px;position:relative;z-index:2}
.earth {position:absolute;left:-90px;bottom:-130px;width:270px;height:270px;border-radius:50%;
  background:radial-gradient(circle at 65% 30%,#BDEBFF,#2E8BE6 45%,#0F3E96 75%,#071C4D);
  box-shadow:0 0 50px #7FC4FF77}
.rock {position:absolute;right:48px;top:30px;width:92px;height:74px;border-radius:46% 54% 60% 40%/52% 44% 56% 48%;
  background:radial-gradient(circle at 35% 30%,#d8c8b0,#7a6a5a 60%,#3a312a);transform:rotate(18deg)}
@media (max-width:640px) {.hero h1{font-size:34px} .rock{width:48px;height:38px;right:14px;top:10px}}
"""


def landing():
    html(f"<style>{HERO_CSS}</style>"
         '<div class="hero"><div class="earth"></div><div class="rock"></div>'
         "<h1>ASTRA-X</h1><p>Explore. Understand. Protect.</p><p>Choose your experience</p></div>")
    left, right = st.columns(2)
    with left.container(border=True):
        st.subheader("🌍 Public Space Explorer")
        st.markdown("- Explore the universe\n- Learn about asteroids\n- Try interactive simulations\n"
                    "- Ask the AI Space Tutor")
        st.button("EXPLORE SPACE", type="primary", on_click=switch, args=("public", "Welcome"),
                  **wide(st.button))
    with right.container(border=True):
        st.subheader("🔬 Research & Analysis")
        st.markdown("- Advanced asteroid analysis\n- Orbital data and trajectories\n"
                    "- Spectral composition analysis\n- Explainable AI risk assessment")
        st.button("ENTER RESEARCH LAB", type="primary", on_click=switch, args=("research", "Research Dashboard"),
                  **wide(st.button))
    st.subheader("Explore · Experiment · Investigate")
    stats([("Explore", "Astronomy for everyone"), ("Experiment", "Models and simulations"),
           ("Investigate", "Deeper scientific analysis")])


# ============================================================================
# Public Portal
# ============================================================================
CARDS = {
    "Asteroid Explorer": ("☄️", "Discover known asteroids"),
    "Space Learning": ("📚", "Learn asteroid science"),
    "Impact Simulator": ("💥", "Experiment with hypothetical impacts"),
    "AI Space Tutor": ("🤖", "Ask science questions"),
    "Space Quiz": ("❓", "Test your knowledge"),
    "Achievements": ("🏅", "Earn learning badges"),
}


def goto_public(page):
    st.session_state["ppage"] = page


def globe(name, key, height=330):
    a = CATALOG[name]
    x, y, z, shade = asteroid_mesh(True, n=45, seed=sum(map(ord, name)))
    dark, bright = TEXTURES[a["colour"]]
    fig = go.Figure(go.Surface(x=x, y=y, z=z, surfacecolor=shade, colorscale=[[0, dark], [1, bright]],
                               cmin=0, cmax=1, showscale=False, hoverinfo="skip"))
    hidden = dict(visible=False)
    style_fig(fig, height, scene=dict(xaxis=hidden, yaxis=hidden, zaxis=hidden, aspectmode="data"))
    show(fig, key)
    st.caption("Drag to rotate. This is an artist-style model, not a photograph or measured shape.")


def p_welcome():
    title("Explore the universe", "Pick a card to begin your journey.")
    left, right = st.columns([1, 1])
    with left:
        st.subheader("Meet Asteroid Apophis!")
        st.write("Learn about its size, composition and safe close approach to Earth in April 2029.")
        st.button("Start exploring", type="primary", on_click=lambda: (explore("99942 Apophis"),
                                                                       goto_public("Asteroid Explorer")))
    with right:
        globe("99942 Apophis", "welcome_globe", 280)
    cols = st.columns(3)
    for i, (page, (icon, text)) in enumerate(CARDS.items()):
        with cols[i % 3].container(border=True):
            st.markdown(f"## {icon}\n**{page}**\n\n{text}")
            st.button("Open", key=f"card_{i}", on_click=goto_public, args=(page,), **wide(st.button))


def p_explorer():
    title("Asteroid Explorer", "Choose an asteroid and learn while you explore.")
    cols = st.columns(3)
    for i, name in enumerate(CATALOG):
        cols[i % 3].button(name, key=f"pick_{i}", on_click=explore, args=(name,), **wide(st.button),
                           type="primary" if st.session_state["pick"] == name else "secondary")
    name = st.session_state["pick"]
    a = CATALOG[name]
    st.header(f"Meet {name}!")
    left, right = st.columns([1, 1])
    with left:
        globe(name, "explorer_globe")
    with right:
        for question, key in [("What is it?", "what"), ("How big is it?", "size"), ("Where is it located?", "where"),
                              ("What is it made of?", "made"), ("Why are scientists studying it?", "why")]:
            with st.expander(question, expanded=key == "what"):
                st.write(a[key])
    with st.expander("What do the science words mean?"):
        for term in ("Orbit", "Close approach", "Density", "Spectrum"):
            st.markdown(f"**{term}:** {GLOSSARY[term]}")
    x, y = st.columns(2)
    x.button("Try an impact experiment", on_click=goto_public, args=("Impact Simulator",))
    y.button("See the same asteroid in the Research Lab", on_click=switch,
             args=("research", "Asteroid Database", name))


def p_learning():
    title("Space Learning", "Short lessons and a plain-language dictionary.")
    for heading, text in LESSONS:
        with st.expander(heading):
            st.write(text)
    st.subheader("Space dictionary")
    query = st.text_input("Search a science word", placeholder="orbit, albedo, airburst…").strip().lower()
    found = [(k, v) for k, v in GLOSSARY.items() if query in k.lower() or query in v.lower()]
    if found:
        table(["Word", "Simple meaning"], found)
    else:
        st.info("No matching word yet. Try asking the AI Space Tutor.")


def p_simulator():
    title("Impact Simulator", "A guided 'what if' experiment. These impacts are imaginary, not predictions.")
    sizes = {"House-sized (20 m)": 20, "Stadium-sized (150 m)": 150, "Skyscraper-sized (340 m)": 340,
             "Mountain-sized (1 km)": 1000}
    materials = {"Dark carbon-rich rock": 1300, "Stony rock": 2700, "Metal": 7800}
    left, right = st.columns([1, 2])
    with left:
        size = st.radio("Step 1 · How big?", list(sizes), index=1)
        material = st.radio("Step 2 · Made of what?", list(materials), index=1)
        speed = st.slider("Step 3 · How fast? (km/s)", 11, 40, 20)
        city = st.selectbox("Step 4 · Where?", list(CITIES), key="city")
    lat, lon, pop, dens = CITIES[city]
    r = run(dict(name=size, city=city, lat=lat, lon=lon, pop=pop, dens=dens, diameter=sizes[size],
                 speed=float(speed), angle=45, density=materials[material], years=0.0, ships=0, probability=None))
    st.session_state["sims"] += 1
    with right:
        stats([("Energy", f"{r['megatons']:,.1f} Mt", "megatons of TNT"),
               ("Crater", crater_text(r), "hole in the ground"),
               ("Windows and light damage", f"{r['radii']['Light damage']:,.1f} km", "distance from the centre"),
               ("How often?", r["interval"], "impacts of this energy")])
        _map(r, False, "Damage zones")
    st.info("Red is total destruction, orange is heavy damage and yellow is light damage. "
            "These are rough classroom estimates.")


TUTOR_QUESTIONS = ["What is an asteroid?", "What is an airburst?", "Can we stop an asteroid?",
                   "What is Apophis made of?"]


def tutor_answer(question):
    """Built-in, plain-language answers from the shared dataset and glossary."""
    q = question.lower()
    for name, a in CATALOG.items():
        if name.split(" ", 1)[1].lower() in q:
            if any(w in q for w in ("made", "composition")):
                return a["made"]
            if any(w in q for w in ("big", "size")):
                return a["size"]
            if "where" in q:
                return a["where"]
            return f"{a['what']} {a['size']} {a['why']}"
    if any(w in q for w in ("stop", "deflect", "protect")):
        return LESSONS[4][1]
    if any(w in q for w in ("danger", "hit", "risk")):
        return LESSONS[3][1]
    for term, meaning in GLOSSARY.items():
        if re.search(rf"\b{re.escape(term.split(' (')[0].lower())}s?\b", q):
            return f"**{term}:** {meaning}"
    return ("I don't have a built-in answer for that yet. Try asking about a word such as orbit or airburst, "
            "or an asteroid such as Bennu.")


def ask_tutor(history, api_key):
    system = ("You are a friendly space tutor for the general public. Use short, simple sentences and explain any "
              "scientific term. Say when you are unsure. Never invent impact probabilities.")
    res = requests.post("https://api.anthropic.com/v1/messages",
                        headers={"x-api-key": api_key, "anthropic-version": "2023-06-01"},
                        json={"model": "claude-sonnet-5-5", "max_tokens": 700, "system": system,
                              "messages": history}, timeout=60)
    res.raise_for_status()
    return "".join(b.get("text", "") for b in res.json()["content"] if b.get("type") == "text")


def p_tutor():
    title("AI Space Tutor", "Ask a science question in your own words.")
    with st.expander("Optional: connect Claude for open questions"):
        api_key = st.text_input("Anthropic API key", type="password", key="anthropic_key")
        st.caption("With a key, your questions are sent to Anthropic and billed to your account.")
    question = None
    for i, (col, q) in enumerate(zip(st.columns(len(TUTOR_QUESTIONS)), TUTOR_QUESTIONS)):
        if col.button(q, key=f"tq_{i}"):
            question = q
    question = st.chat_input("Ask about space…") or question
    chat = st.session_state["tutor"]
    if question:
        history = [{"role": m["role"], "content": m["content"]} for m in chat[-8:]]
        history.append({"role": "user", "content": question})
        try:
            reply = ask_tutor(history, api_key) if api_key else tutor_answer(question)
        except Exception as exc:
            reply = tutor_answer(question)
        chat += [{"role": "user", "content": question}, {"role": "assistant", "content": reply}]
    for m in chat:
        with st.chat_message(m["role"]):
            st.markdown(m["content"])


def p_quiz():
    title("Space Quiz", "Answer all six, then check your score.")
    with st.form("quiz"):
        picks = [st.radio(f"{i + 1}. {q}", options, index=None, key=f"quiz_{i}")
                 for i, (q, options, _, _) in enumerate(QUIZ)]
        sent = st.form_submit_button("Check my answers", type="primary")
    if sent:
        score = sum(p == options[right] for p, (_, options, right, _) in zip(picks, QUIZ))
        st.session_state["quiz_best"] = max(st.session_state["quiz_best"], score)
        st.success(f"You scored {score} out of {len(QUIZ)}.")
        for p, (q, options, right, why) in zip(picks, QUIZ):
            st.write(f"{'✅' if p == options[right] else '❌'} {q} Answer: {options[right]}. {why}")


def p_achievements():
    title("Achievements", "Badges for this visit. They reset when you close the app.")
    s = st.session_state
    badges = [("🔭 First Look", "Explore one asteroid", len(s["explored"]), 1),
              ("🪐 Asteroid Collector", "Explore four asteroids", len(s["explored"]), 4),
              ("💥 Experimenter", "Run the impact simulator", min(s["sims"], 1), 1),
              ("💬 Curious Mind", "Ask the Space Tutor a question", min(len(s["tutor"]) // 2, 1), 1),
              ("🎓 Quiz Master", "Score 5 or more in the quiz", s["quiz_best"], 5)]
    for name, goal, done, need in badges:
        with st.container(border=True):
            st.markdown(f"**{name}** {'· earned' if done >= need else '· locked'}")
            st.caption(f"{goal} ({min(done, need)}/{need})")
            bar(done / need, "ok" if done >= need else "acc2")


PUBLIC_PAGES = {"Welcome": p_welcome, "Asteroid Explorer": p_explorer, "Space Learning": p_learning,
                "Impact Simulator": p_simulator, "AI Space Tutor": p_tutor, "Space Quiz": p_quiz,
                "Achievements": p_achievements}


# ============================================================================
# Research Console: new screens
# ============================================================================
ELEMENTS = [("e", "Eccentricity", ""), ("a", "Semi-major axis", "AU"), ("q", "Perihelion distance", "AU"),
            ("ad", "Aphelion distance", "AU"), ("i", "Inclination", "deg"), ("om", "Longitude of ascending node", "deg"),
            ("w", "Argument of perihelion", "deg"), ("ma", "Mean anomaly", "deg"), ("per", "Orbital period", "days")]


def parse_orbit(payload):
    """Orbital elements with 1-sigma uncertainties from a JPL SBDB response."""
    orbit = payload.get("orbit") or {}
    elements = {x.get("name"): (_num(x.get("value")), _num(x.get("sigma"))) for x in orbit.get("elements", [])}
    return dict(name=(payload.get("object") or {}).get("fullname", "").strip(),
                des=(payload.get("object") or {}).get("des"), elements=elements,
                **{k: orbit.get(k) for k in ("epoch", "moid", "condition_code", "data_arc", "n_obs_used",
                                             "first_obs", "last_obs", "rms")})


def orbit_points(a, e, inc, node, peri, n=300):
    """Heliocentric ecliptic x, y, z (AU) of an elliptical orbit. Angles in degrees."""
    nu = np.linspace(0, 2 * np.pi, n)
    r = a * (1 - e**2) / (1 + e * np.cos(nu))
    inc, node, peri = map(math.radians, (inc, node, peri))
    u = nu + peri
    x = r * (math.cos(node) * np.cos(u) - math.sin(node) * np.sin(u) * math.cos(inc))
    y = r * (math.sin(node) * np.cos(u) + math.cos(node) * np.sin(u) * math.cos(inc))
    z = r * np.sin(u) * math.sin(inc)
    return x, y, z


def orbital_analysis():
    title("Orbital Analysis", "Orbital elements, uncertainties, trajectory and close approaches from JPL.")
    query = st.text_input("Name, number or designation", key="orbit_query").strip()
    if not query:
        st.info("Enter an asteroid to analyse.")
        return
    try:
        o = parse_orbit(_get(SSD + "/sbdb.api", (("sstr", query),)))
    except Exception as exc:
        st.error(f"JPL SBDB could not be reached ({type(exc).__name__}). Orbital data needs a connection.")
        return
    el = o["elements"]
    if not el:
        st.warning("No single orbit found. Try the asteroid's number or exact designation.")
        return
    st.subheader(o["name"])
    stats([("Earth MOID", f"{o['moid']} AU" if o["moid"] else "—", "minimum orbit intersection distance"),
           ("Orbit condition code", o["condition_code"] or "—", "0 = well known, 9 = very uncertain"),
           ("Observations used", o["n_obs_used"] or "—", f"data arc {o['data_arc'] or '—'} days"),
           ("Observation span", f"{o['first_obs'] or '—'} to {o['last_obs'] or '—'}", f"epoch JD {o['epoch']}")])
    left, right = st.columns([1, 1])
    with left:
        table(["Element", "Value", "1-σ uncertainty", "Unit"],
              [[label, f"{el[k][0]:.8g}", f"{el[k][1]:.2g}" if el[k][1] is not None else "—", unit]
               for k, label, unit in ELEMENTS if k in el and el[k][0] is not None])
    with right:
        need = [el.get(k, (None, None))[0] for k in ("a", "e", "i", "om", "w")]
        if all(v is not None for v in need) and 0 <= need[1] < 1:
            c = pal()
            fig = go.Figure()
            for label, args, colour in [("Earth (circular approx.)", (1, 0, 0, 0, 0), c["acc"]),
                                        (o["name"], need, c["warn"])]:
                x, y, z = orbit_points(*args)
                fig.add_trace(go.Scatter3d(x=x, y=y, z=z, mode="lines", name=label, line=dict(color=colour, width=5)))
            fig.add_trace(go.Scatter3d(x=[0], y=[0], z=[0], mode="markers", name="Sun",
                                       marker=dict(color="#FFD54A", size=7)))
            style_fig(fig, 430, scene=dict(aspectmode="data", xaxis_title="AU", yaxis_title="AU", zaxis_title="AU"),
                      legend=dict(orientation="h"))
            show(fig, "orbit")
            st.caption("Two-body ellipses from the osculating elements. Planetary perturbations are not propagated.")
        else:
            st.info("This orbit cannot be drawn as an ellipse.")
    st.subheader("Close approaches within 0.2 AU, next 100 years")
    today = datetime.date.today()
    try:
        cad = parse_cad(_get(SSD + "/cad.api", (("des", o["des"]), ("date-min", today.isoformat()),
                                                ("date-max", f"{today.year + 100}-01-01"), ("dist-max", "0.2"))))
    except Exception as exc:
        st.warning(f"Close-approach data unavailable ({type(exc).__name__}).")
        return
    if not cad:
        st.caption("None listed.")
        return
    table(["Date (TDB)", "Nominal distance (AU)", "Min (AU)", "Max (AU)", "Relative speed (km/s)"],
          [[x.get("cd"), f"{float(x['dist']):.5f}", f"{float(x['dist_min']):.5f}", f"{float(x['dist_max']):.5f}",
            f"{float(x['v_rel']):.2f}"] for x in cad[:25]])


def asteroid_database():
    title("Asteroid Database", "Reference catalogue, live JPL lookup and 3D inspection.")
    records, model = st.tabs(["Records", "3D model"])
    with records:
        table(["Object", "Diameter (m)", "Density (kg/m³)", "Taxonomy", "Basis"],
              [[n, f"{a['diameter']:,}", f"{a['density']:,}", a["taxonomy"], "approximate reference"]
               for n, a in CATALOG.items()])
        names = list(CATALOG)
        left, right = st.columns([3, 1])
        name = left.selectbox("Select a reference object", names, index=names.index(st.session_state["pick"]))
        right.button("Use as current object", type="primary", on_click=use_asteroid, args=(name,))
        st.button("Open this object in the Public Portal", on_click=switch,
                  args=("public", "Asteroid Explorer", name))
        st.subheader("Live JPL lookup (SBDB / CAD / Sentry)")
        st.text_input("Name, number or designation", key="real_query", placeholder="Apophis, 433, 2024 YR4")
        st.button("Look up", on_click=load_real)
        if st.session_state["load_msg"]:
            getattr(st, st.session_state["load_msg"][0])(st.session_state["load_msg"][1])
        if st.session_state["loaded"]:
            st.subheader("Objects loaded in this session")
            table(["Object", "Diameter", "Diameter source", "Density", "Density source", "Speed", "Speed source"],
                  [[n, f"{p['diameter']:,} m", p["diameter_src"], f"{p['density']:,}", p["density_src"],
                    f"{p['speed']:.1f} km/s", p["speed_src"]] for n, p in st.session_state["loaded"].items()])
    with model:
        viewer_3d()


def research_dashboard():
    panels = [("Asteroid Tracking", "Orbital and observational data", "Orbital Analysis"),
              ("Close Approach", "Upcoming close approaches", "Orbital Analysis"),
              ("Composition Analysis", "Material classification", "Composition Analyzer"),
              ("Spectral Analysis", "Spectral signatures", "Spectral Analyzer"),
              ("Impact Modelling", "Energy and crater estimates", "Impact Physics"),
              ("AI Risk Analysis", "Explainable risk factors", "Explainable AI")]
    cols = st.columns(3)
    for i, (heading, text, page) in enumerate(panels):
        with cols[i % 3].container(border=True):
            st.markdown(f"**{heading}**")
            st.caption(text)
            st.button("Open", key=f"panel_{i}", on_click=go_to, args=(page,))
    mission_control()


def risk_detective():
    """Answers the five evidence questions for the current research scenario."""
    explainable_ai()
    st.divider()
    st.header("AI Risk Detective")
    choice, probability = st.session_state.get("probability", ("", None))
    r = current()
    if not choice.startswith("Current scenario"):
        st.info("The evidence trail below describes the current scenario. Choose it in the list above, or load an "
                "object in the Asteroid Database, to investigate that object.")
        probability = r.get("probability")
    real = st.session_state["loaded"].get(st.session_state["preset"][6:]) \
        if st.session_state["preset"].startswith("Real: ") else None
    unedited = real and not r["name"].endswith(", edited")
    parts = attribution(r["diameter"], r["speed"], r["density"])
    ranked = sorted(("Diameter", "Velocity", "Density"), key=lambda k: -abs(parts[k]))
    st.subheader(f"Case file: {r['name']}")
    st.markdown("**1. Which parameters influenced the assessment?**")
    table(["Rank", "Parameter", "Energy factor vs reference"],
          [[i, k, f"×{10 ** parts[k]:.2f}"] for i, k in enumerate(ranked, 1)])
    st.markdown("**2. What data supports it?**")
    sources = [(label, real.get(f"{key}_src") if unedited else "user-set scenario input")
               for label, key in (("Diameter", "diameter"), ("Density", "density"), ("Velocity", "speed"))]
    sources.append(("Impact probability", "JPL Sentry or entered value" if probability else "none available"))
    table(["Quantity", "Source"], sources)
    st.markdown("**3. How reliable is the information?**")
    weak = [k for k, v in sources[:3] if any(w in str(v) for w in ("assumed", "user-set", "typical", "approximate",
                                                                     "estimated", "hypothetical", "kept"))]
    level = "Higher" if not weak else "Moderate" if len(weak) == 1 else "Low"
    html(chip(f"Input reliability: {level}", {"Higher": "ok", "Moderate": "warn", "Low": "crit"}[level]))
    st.caption("Rule: counts inputs that are assumed, estimated or user-set. It is not a statistical confidence.")
    st.markdown("**4. What uncertainties remain?**")
    for u in uncertainty(r["diameter"], r["speed"], r["angle"], r["density"]):
        st.write(f"• {u['label']}: {u['low']:,.1f} to {u['high']:,.1f} Mt")
    st.write("• Porosity, material strength and fragmentation are not modelled.")
    st.markdown("**5. What needs further investigation?**")
    todo = {"Diameter": "Measure size with radar or thermal infrared observations.",
            "Density": "Constrain composition with spectroscopy; density needs a mass measurement.",
            "Velocity": "Refine the orbit with more astrometry."}
    for k in weak:
        st.write(f"• {todo[k]}")
    if not probability:
        st.write("• Check JPL Sentry and ESA NEOCC for an impact probability.")
    elif not weak:
        st.write("• Keep monitoring as new observations arrive.")


def composition_page():
    a, b = st.tabs(["Analyzer", "Composition Impact Lab"])
    with a:
        composition_analyzer()
    with b:
        composition_lab()


def reports_page():
    a, b = st.tabs(["Reports", "Validation Center"])
    with a:
        scientific_reports()
    with b:
        validation_center()


# ============================================================================
# AI STAFF / shared constants
# ============================================================================
OUT_DIR = "outputs"          # audit log, GeoJSON exports, alerts
SNAP_DIR = "snapshots"        # daily Sentry snapshots


# ============================================================================
# AI STAFF / physics
# All names prefixed phys_ so they cannot overwrite the main app's own (different) versions.
# ============================================================================
phys_TNT_J_PER_MT = 4.184e15
phys_HIROSHIMA_MT = 0.015
phys_TSAR_BOMBA_MT = 50

# Damage radius = K * (megatons ** 1/3), in km.
phys_K_RINGS = {"Total destruction": 2.5, "Heavy damage": 6.0, "Light damage": 15.0}
phys_RING_ORDER = ["Total destruction", "Heavy damage", "Light damage"]
phys_DEATH_RATE = {"Total destruction": 0.90, "Heavy damage": 0.50, "Light damage": 0.05}

# Deflection assumptions
phys_SHIP_MASS = 570          # kg   (DART-class impactor)
phys_SHIP_SPEED = 6100        # m/s
phys_BETA = 3.6               # momentum enhancement
phys_EARTH_RADIUS = 6.4e6     # m    (miss distance needed)
phys_SECONDS_PER_YEAR = 3.156e7
phys_G = 6.674e-11
phys_TRACTOR_MASS = 20_000    # kg
phys_NUKE_MT = 1.0
phys_COUPLING = 0.01
phys_EJECTA_SPEED = 1000      # m/s
phys_SOUND_SPEED_KMS = 0.343

phys_CITIES = {
    "New Delhi": (28.6139, 77.2090, 16_800_000, 11_300),
    "Mumbai": (19.0760, 72.8777, 12_500_000, 20_700),
    "New York": (40.7128, -74.0060, 8_300_000, 11_000),
    "London": (51.5074, -0.1278, 9_000_000, 5_700),
    "Tokyo": (35.6762, 139.6503, 9_700_000, 15_600),
    "Paris": (48.8566, 2.3522, 2_100_000, 20_600),
    "Sydney": (-33.8688, 151.2093, 5_300_000, 2_000),
}

# name: (diameter m, speed km/s, angle deg, density kg/m3)
phys_PRESETS = {
    "Custom": (100, 20, 45, 3000),
    "Chelyabinsk 2013 (small)": (20, 19, 18, 3300),
    "Tunguska 1908 (medium)": (50, 15, 45, 2500),
    "Apophis (hypothetical hit)": (340, 12.6, 45, 3200),
    "Bennu (hypothetical hit)": (490, 12.7, 45, 1190),
    "Dinosaur killer (huge)": (10000, 20, 60, 3000),
}


def phys_sig(x, n=4):
    """Round to n significant figures (keeps tool output compact)."""
    if x == 0 or not math.isfinite(x):
        return x
    return round(x, -int(math.floor(math.log10(abs(x)))) + (n - 1))


def phys_seismic_magnitude(energy_j):
    return 0.67 * math.log10(energy_j) - 5.87


def phys_impact_interval_text(megatons):
    if megatons >= 1e6:
        return "about once per 100 million years or rarer"
    per_year = 3.7 * (megatons * 1000) ** -0.9      # Brown et al. 2002 (kt)
    years = 1 / per_year
    if years < 1:
        return "more than once a year"
    return f"about once every {years:,.0f} years"


def phys_simulate_impact(diameter_m, speed_kms, angle_deg, density):
    """Return every simulated quantity as a dict (rounded to 4 significant figures)."""
    mass = density * (4 / 3) * math.pi * (diameter_m / 2) ** 3
    v = speed_kms * 1000
    energy = 0.5 * mass * v ** 2
    megatons = energy / phys_TNT_J_PER_MT
    cube_root = megatons ** (1 / 3)
    radii = {name: K * cube_root for name, K in phys_K_RINGS.items()}
    airburst = diameter_m < 60 and density < 4000
    crater_km = 0.0
    if not airburst:
        crater_m = (1.161 * (density / 2500) ** (1 / 3) * diameter_m ** 0.78
                    * v ** 0.44 * 9.81 ** -0.22
                    * math.sin(math.radians(angle_deg)) ** (1 / 3))
        crater_km = crater_m * 1.25 / 1000
    return {
        "mass_kg": phys_sig(mass),
        "energy_joules": phys_sig(energy),
        "megatons_tnt": phys_sig(megatons),
        "hiroshima_bomb_equivalents": phys_sig(megatons / phys_HIROSHIMA_MT),
        "tsar_bomba_equivalents": phys_sig(megatons / phys_TSAR_BOMBA_MT),
        "damage_radii_km": {k: phys_sig(r) for k, r in radii.items()},
        "airburst": airburst,
        "crater_diameter_km": phys_sig(crater_km),
        "earthquake_magnitude": round(phys_seismic_magnitude(energy), 1),
        "blast_arrival_minutes_at_light_damage_edge":
            phys_sig(radii["Light damage"] / phys_SOUND_SPEED_KMS / 60),
        "typical_recurrence_of_this_energy": phys_impact_interval_text(megatons),
    }


def phys_people_within(r_km, pop, density):
    """People inside radius r, treating the city as a uniform disc."""
    city_radius = math.sqrt(pop / density / math.pi)
    return pop * min(1.0, (r_km / city_radius) ** 2)


def phys_city_radius_km(pop, density):
    return math.sqrt(pop / density / math.pi)


def phys_casualties(radii, pop, dens):
    """People in each ring (no double counting) and estimated deaths."""
    total_in = phys_people_within(radii["Total destruction"], pop, dens)
    heavy_in = phys_people_within(radii["Heavy damage"], pop, dens) - total_in
    light_in = phys_people_within(radii["Light damage"], pop, dens) - total_in - heavy_in
    people = {"Total destruction": total_in, "Heavy damage": heavy_in,
              "Light damage": light_in}
    deaths = sum(people[z] * phys_DEATH_RATE[z] for z in people)
    return people, deaths


def phys_deflection(mass, years, ships):
    """Can `ships` kinetic impactors move the asteroid enough in `years`?"""
    dv_per_ship = phys_BETA * phys_SHIP_MASS * phys_SHIP_SPEED / mass
    dv_needed = phys_EARTH_RADIUS / (years * phys_SECONDS_PER_YEAR) if years > 0 else float("inf")
    ships_needed = math.ceil(dv_needed / dv_per_ship) if years > 0 else None
    return dv_per_ship * ships, dv_needed, ships_needed


def phys_compare_deflection(mass, diameter_m, years):
    """Three phys_deflection methods side by side (list of dicts, no pandas)."""
    if years <= 0:
        return []
    need = phys_EARTH_RADIUS / (years * phys_SECONDS_PER_YEAR)
    methods = [
        ("Kinetic impactor (DART-style)", phys_BETA * phys_SHIP_MASS * phys_SHIP_SPEED / mass, 200, "spacecraft"),
        ("Gravity tractor", phys_G * phys_TRACTOR_MASS / diameter_m ** 2 * years * phys_SECONDS_PER_YEAR, 3, "tractors"),
        ("Nuclear standoff blast (1 Mt)",
         2 * phys_COUPLING * phys_NUKE_MT * phys_TNT_J_PER_MT / (mass * phys_EJECTA_SPEED), 10, "devices"),
    ]
    rows = []
    for name, dv, limit, unit in methods:
        n = math.ceil(need / dv)
        rows.append({"method": name, "push_per_unit_m_per_s": float(f"{dv:.3e}"),
                     "units_needed": n, "unit": unit,
                     "realistic_with_todays_technology": n <= limit,
                     "practical_limit_assumed": limit})
    return rows


# ============================================================================
# AI STAFF / risk monitoring rules (NASA/JPL Sentry)
# ============================================================================
SENTRY_URL = "https://ssd-api.jpl.nasa.gov/sentry.api"
LEVELS = ["INFO", "WATCH", "ALERT", "CRITICAL"]
RANK = {name: i for i, name in enumerate(LEVELS)}

# --- escalation thresholds (edit here) ------------------------------------
PS_WATCH = -2.0          # cumulative Palermo value that deserves attention
PS_ALERT = 0.0           # Palermo >= 0: risk above the background level
TORINO_ALERT = 1
TORINO_CRITICAL = 3
IP_JUMP_BIG = 10.0       # impact probability x10 ...
IP_JUMP_BIG_MIN_PS = -4.0  # ... only matters if the object is not negligible
IP_JUMP_SMALL = 3.0
# ---------------------------------------------------------------------------


def _f(x, default=None):
    try:
        return float(x)
    except (TypeError, ValueError):
        return default


def normalize(rec):
    ts = rec.get("ts_max")
    ts = int(float(ts)) if ts not in (None, "") else 0
    diameter_km = _f(rec.get("diameter"))
    return {
        "des": rec.get("des") or rec.get("id"),
        "fullname": (rec.get("fullname") or rec.get("des") or "").strip(),
        "impact_probability": _f(rec.get("ip"), 0.0),
        "palermo_cumulative": _f(rec.get("ps_cum")),
        "palermo_max": _f(rec.get("ps_max")),
        "torino_max": ts,
        "diameter_m": round(diameter_km * 1000) if diameter_km is not None else None,
        "v_inf_kms": _f(rec.get("v_inf")),
        "n_virtual_impactors": rec.get("n_imp"),
        "last_observed": rec.get("last_obs"),
        "year_range": rec.get("range"),
    }


def fetch_sentry_list(http):
    """Current Sentry summary list as normalised records."""
    resp = http.get_json(SENTRY_URL)
    if "data" not in resp:
        raise RuntimeError(f"Unexpected Sentry response: {str(resp)[:150]}")
    return [normalize(r) for r in resp["data"]]


def lookup_sentry_object(http, des):
    """Details for one object, or an explicit 'not on the list' answer."""
    resp = http.get_json(SENTRY_URL, params={"des": des})
    err = resp.get("error")
    if err == "specified object not found":
        return {"designation": des, "on_sentry_list": False,
                "meaning": "NASA Sentry has never listed this object as having a "
                           "non-zero impact probability. This is not proof about "
                           "other agencies' lists or that data are complete."}
    if err == "specified object removed":
        return {"designation": des, "on_sentry_list": False, "removed_from_sentry": resp.get("removed"),
                "meaning": "Object was on the Sentry list but has since been removed "
                           "(usually because new observations ruled out impact)."}
    if err:
        raise RuntimeError(f"Sentry error: {err}")
    s = resp["summary"]
    diameter_km = _f(s.get("diameter"))
    v_inf = _f(s.get("v_inf"))
    v_imp = _f(s.get("v_imp"))
    if v_imp is None and v_inf is not None:
        v_imp = math.sqrt(v_inf ** 2 + 11.2 ** 2)          # add Earth's escape speed
    dates = sorted(d["date"] for d in resp.get("data", []) if d.get("date"))
    return {
        "designation": s.get("des"),
        "full_name": s.get("fullname"),
        "on_sentry_list": True,
        "impact_probability_cumulative": _f(s.get("ip")),
        "palermo_cumulative": _f(s.get("ps_cum")),
        "torino_max": int(float(s["ts_max"])) if s.get("ts_max") not in (None, "") else 0,
        "diameter_m": round(diameter_km * 1000) if diameter_km else None,
        "number_of_possible_impact_dates": s.get("n_imp"),
        "first_possible_impact_date": dates[0] if dates else None,
        "last_possible_impact_date": dates[-1] if dates else None,
        "last_observed": s.get("last_obs"),
        "diameter_m_for_simulation": round(diameter_km * 1000) if diameter_km else None,
        "impact_speed_kms_for_simulation": round(v_imp, 1) if v_imp else None,
        "note": "Torino 0 = no unusual hazard. Impact probability is the cumulative "
                "chance over all listed dates and is usually revised downward as "
                "observations improve.",
    }


# ------------------------------------------------------------------ diffing
def _torino_level(ts):
    if ts >= TORINO_CRITICAL:
        return "CRITICAL"
    if ts >= TORINO_ALERT:
        return "ALERT"
    return "WATCH"


def classify_change(old, new):
    """(level, reasons) for one object, or None if nothing meaningful changed."""
    reasons, level = [], -1

    def bump(name, why):
        nonlocal level
        level = max(level, RANK[name])
        reasons.append(why)

    if old is None:                                        # newly listed
        ts, ps = new["torino_max"], new["palermo_cumulative"]
        if ts >= TORINO_ALERT:
            bump(_torino_level(ts), f"new object with Torino {ts}")
        elif ps is not None and ps >= PS_ALERT:
            bump("ALERT", f"new object with Palermo {ps}")
        elif ps is not None and ps >= PS_WATCH:
            bump("WATCH", f"new object with Palermo {ps}")
        else:
            bump("INFO", "new low-risk object added to the list")
    elif new is None:                                      # removed
        bump("INFO", "removed from the Sentry list (impact ruled out or list revised)")
    else:
        if new["torino_max"] > old["torino_max"]:
            bump(_torino_level(new["torino_max"]),
                 f"Torino rating rose {old['torino_max']} -> {new['torino_max']}")
        elif new["torino_max"] < old["torino_max"]:
            bump("WATCH", f"Torino rating fell {old['torino_max']} -> {new['torino_max']}")
        po, pn = old["palermo_cumulative"], new["palermo_cumulative"]
        if po is not None and pn is not None:
            if po < PS_ALERT <= pn:
                bump("ALERT", f"Palermo value crossed {PS_ALERT} ({po} -> {pn})")
            elif po < PS_WATCH <= pn:
                bump("WATCH", f"Palermo value crossed {PS_WATCH} ({po} -> {pn})")
        io, i_new = old["impact_probability"], new["impact_probability"]
        if io and io > 0 and i_new is not None:
            ratio = i_new / io
            ps_now = pn if pn is not None else -99
            if ratio >= IP_JUMP_BIG and ps_now >= IP_JUMP_BIG_MIN_PS:
                bump("WATCH", f"impact probability rose x{ratio:.1f}")
            elif ratio >= IP_JUMP_SMALL and ps_now >= PS_WATCH:
                bump("WATCH", f"impact probability rose x{ratio:.1f}")
            elif ratio <= 1 / IP_JUMP_BIG and (po is not None and po >= PS_WATCH):
                bump("INFO", f"impact probability fell sharply (x{ratio:.2f})")
    if level < 0:
        return None
    return LEVELS[level], reasons


def diff_lists(old_records, new_records):
    """Meaningful changes between two snapshots, most serious first."""
    old = {r["des"]: r for r in old_records}
    new = {r["des"]: r for r in new_records}
    changes = []
    for des in sorted(set(old) | set(new)):
        res = classify_change(old.get(des), new.get(des))
        if res is None:
            continue
        level, reasons = res
        o, n = old.get(des), new.get(des)
        ctype = "new" if o is None else "removed" if n is None else "changed"
        changes.append({"des": des, "fullname": (n or o)["fullname"], "change_type": ctype,
                        "level": level, "reasons": reasons, "before": o, "after": n})
    changes.sort(key=lambda c: -RANK[c["level"]])
    return changes


def at_or_above(changes, minimum="WATCH"):
    return [c for c in changes if RANK[c["level"]] >= RANK[minimum]]


def standing_concerns(records):
    """Objects that are above the attention thresholds right now (context, not news)."""
    out = [r for r in records
           if r["torino_max"] >= TORINO_ALERT
           or (r["palermo_cumulative"] is not None and r["palermo_cumulative"] >= PS_WATCH)]
    return sorted(out, key=lambda r: -(r["palermo_cumulative"] or -99))


# ---------------------------------------------------------------- snapshots
def load_latest_snapshot(snap_dir):
    p = Path(snap_dir) / "sentry_latest.json"
    if not p.exists():
        return None
    return json.loads(p.read_text(encoding="utf-8"))


def save_snapshot(snap_dir, records):
    d = Path(snap_dir)
    d.mkdir(parents=True, exist_ok=True)
    now = dt.datetime.now(dt.timezone.utc)
    payload = {"fetched_utc": now.isoformat(timespec="seconds"),
               "count": len(records), "objects": records}
    text = json.dumps(payload, indent=1)
    (d / f"sentry_{now:%Y%m%d_%H%M}.json").write_text(text, encoding="utf-8")
    (d / "sentry_latest.json").write_text(text, encoding="utf-8")
    return payload


# ============================================================================
# AI STAFF / HTTP client
# ============================================================================
USER_AGENT = "asteroid-ai/1.0 (educational planetary-defence decision support)"


class HttpClient:
    def get_json(self, url, params=None, timeout=25):
        if params:
            url += ("&" if "?" in url else "?") + urllib.parse.urlencode(params)
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        return self._open(req, timeout)

    def post_form(self, url, data, timeout=60):
        body = urllib.parse.urlencode(data).encode("utf-8")
        req = urllib.request.Request(url, data=body, headers={"User-Agent": USER_AGENT})
        return self._open(req, timeout)

    @staticmethod
    def _open(req, timeout):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            # Some APIs (e.g. NASA Sentry) explain errors in a JSON body.
            body = e.read().decode("utf-8", "replace")
            try:
                return json.loads(body)
            except ValueError:
                raise RuntimeError(f"HTTP {e.code} from {req.full_url[:70]}") from e
        except urllib.error.URLError as e:
            raise RuntimeError(f"Network error: {e.reason}") from e
        except ValueError as e:
            raise RuntimeError("Server returned something that is not JSON") from e


# ============================================================================
# AI STAFF / numeric guardrail
# ============================================================================
_DATE_OR_TIME = re.compile(r"\b\d{4}-\d{2}-\d{2}(?:[.T]\d+)?\b|\b\d{1,2}:\d{2}(?::\d{2})?\b")
_NUM = re.compile(
    r"(?<![\w.])(\d[\d,]*(?:\.\d+)?(?:[eE][+-]?\d+)?)"
    r"(?:\s*(trillion|billion|million|thousand|lakh|crore)\b)?"
    r"(?:\s+([A-Za-z]+))?",
    re.I,
)
_MULT = {"thousand": 1e3, "lakh": 1e5, "million": 1e6, "crore": 1e7,
         "billion": 1e9, "trillion": 1e12}
_TIME_WORDS = {"year", "years", "yr", "yrs", "day", "days", "week", "weeks",
               "month", "months", "hour", "hours", "hr", "hrs", "minute", "minutes",
               "min", "mins", "second", "seconds", "sec", "secs"}


def extract_numbers(text):
    """Return [(value, token, decimals, next_word)] for every number in text."""
    text = _DATE_OR_TIME.sub(" ", text)
    found = []
    for m in _NUM.finditer(text):
        raw = m.group(1).rstrip(",").replace(",", "")
        try:
            value = float(raw)
        except ValueError:
            continue
        decimals = len(raw.split(".")[1].split("e")[0].split("E")[0]) if "." in raw else 0
        mult = m.group(2)
        if mult:
            value *= _MULT[mult.lower()]
        found.append((value, m.group(0).strip(), decimals, (m.group(3) or "").lower(), bool(mult)))
    return found


def collect_numbers(obj, out=None):
    """Collect every number found anywhere inside a JSON-like object."""
    if out is None:
        out = set()
    if isinstance(obj, bool):
        return out
    if isinstance(obj, (int, float)):
        out.add(float(obj))
    elif isinstance(obj, str):
        for value, *_ in extract_numbers(obj):
            out.add(value)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            collect_numbers(k, out)
            collect_numbers(v, out)
    elif isinstance(obj, (list, tuple, set)):
        for v in obj:
            collect_numbers(v, out)
    return out


def _is_known(value, decimals, known, tol=0.03):
    for k in known:
        if k == 0:
            if value == 0:
                return True
            continue
        allowed = max(tol, (0.5 * 10 ** -decimals) / abs(value) if value else tol)
        if abs(value - k) <= allowed * abs(k):
            return True
    return False


def find_unverified(text, known, tol=0.03):
    """Figures in `text` that match no number in `known` (within rounding).

    Ignored on purpose: small whole numbers (< 10), years, dates, clock times,
    durations (days, years, minutes ...), and any line containing "exercise-only".
    """
    problems, seen = [], set()
    for line in text.splitlines():
        if "exercise-only" in line.lower():
            continue
        for value, token, decimals, next_word, had_mult in extract_numbers(line):
            if next_word in _TIME_WORDS:
                continue
            if not had_mult and decimals == 0 and (value < 10 or 1900 <= value <= 2200):
                continue
            if _is_known(value, decimals, known, tol):
                continue
            if token not in seen:
                seen.add(token)
                problems.append({"figure": token, "value": value})
    return problems


# ============================================================================
# AI STAFF / audit log
# ============================================================================
def _now():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")


class AuditLog:
    def __init__(self, path="outputs/audit_log.jsonl"):
        self.path = Path(path)

    # ------------------------------------------------------------- internals
    def _lines(self):
        if not self.path.exists():
            return []
        return [ln for ln in self.path.read_text(encoding="utf-8").splitlines() if ln.strip()]

    def _last_hash(self):
        lines = self._lines()
        return json.loads(lines[-1])["hash"] if lines else "GENESIS"

    @staticmethod
    def _digest(prev, body):
        raw = json.dumps(body, sort_keys=True, ensure_ascii=False)
        return hashlib.sha256((prev + raw).encode("utf-8")).hexdigest()

    def _append(self, body):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        prev = self._last_hash()
        body = {**body, "prev": prev}
        line = json.dumps({"hash": self._digest(prev, body), "body": body}, ensure_ascii=False)
        with self.path.open("a", encoding="utf-8") as fh:
            fh.write(line + "\n")

    # ------------------------------------------------------------------- API
    def record_run(self, agent, model, task, text, tool_calls, unverified, run_id=None):
        run_id = run_id or uuid.uuid4().hex[:8]
        self._append({"ts": _now(), "event": "run", "run_id": run_id, "agent": agent,
                      "model": model, "task": task, "text": text,
                      "tool_calls": tool_calls, "unverified_figures": unverified})
        return run_id

    def decide(self, run_id, decision, approver, note=""):
        if decision not in ("APPROVED", "REJECTED"):
            raise ValueError("decision must be APPROVED or REJECTED")
        if not approver.strip():
            raise ValueError("An approver name is required")
        self._append({"ts": _now(), "event": "decision", "run_id": run_id,
                      "decision": decision, "approver": approver.strip(), "note": note})

    def status(self, run_id):
        """DRAFT until a human approves or rejects it; the latest decision wins."""
        state = "DRAFT"
        for ln in self._lines():
            b = json.loads(ln)["body"]
            if b.get("run_id") == run_id and b["event"] == "decision":
                state = f"{b['decision']} by {b['approver']} at {b['ts']}"
        return state

    def verify_chain(self):
        """(True, None) if intact, else (False, first_bad_line_number)."""
        prev = "GENESIS"
        for i, ln in enumerate(self._lines(), start=1):
            entry = json.loads(ln)
            if entry["body"].get("prev") != prev or entry["hash"] != self._digest(prev, entry["body"]):
                return False, i
            prev = entry["hash"]
        return True, None


# ============================================================================
# AI STAFF / tools the agents may call
# ============================================================================
OVERPASS_URL = "https://overpass-api.de/api/interpreter"
MAX_SEARCH_KM = 60            # keeps OpenStreetMap queries fast and polite

FACILITY_TAGS = {             # category -> OpenStreetMap filter
    "hospital": '["amenity"="hospital"]',
    "power_plant": '["power"="plant"]',
    "airport": '["aeroway"="aerodrome"]',
    "fire_station": '["amenity"="fire_station"]',
    "police": '["amenity"="police"]',
    "school": '["amenity"="school"]',
}
DEFAULT_FACILITY_CATEGORIES = ["hospital", "power_plant", "airport", "fire_station"]


# ------------------------------------------------------------------ geometry
def haversine_km(lat1, lon1, lat2, lon2):
    r = 6371.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = p2 - p1, math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def destination(lat, lon, bearing_rad, dist_km):
    r = 6371.0
    d = dist_km / r
    p1, l1 = math.radians(lat), math.radians(lon)
    p2 = math.asin(math.sin(p1) * math.cos(d) + math.cos(p1) * math.sin(d) * math.cos(bearing_rad))
    l2 = l1 + math.atan2(math.sin(bearing_rad) * math.sin(d) * math.cos(p1),
                         math.cos(d) - math.sin(p1) * math.sin(p2))
    return [round(math.degrees(l2), 5), round(math.degrees(p2), 5)]      # GeoJSON = [lon, lat]


def circle_polygon(lat, lon, radius_km, n=72):
    ring = [destination(lat, lon, 2 * math.pi * i / n, radius_km) for i in range(n)]
    ring.append(ring[0])
    return [ring]


def ring_of(distance_km, radii):
    for name in phys_RING_ORDER:
        if distance_km <= radii[name]:
            return name
    return None


# ------------------------------------------------------------------- schemas
def _tool_num(desc):
    return {"type": "number", "description": desc}


TOOL_SCHEMAS = {
    "run_simulation": {
        "description": (
            "Simulate an asteroid impact: energy, damage radii (total / heavy / light), crater, "
            "earthquake, blast arrival time. Also sets the target location for the other tools. "
            "Give a known city, OR lat+lon+population+people_per_km2 for any other place. "
            f"Known cities: {', '.join(phys_CITIES)}."),
        "input_schema": {"type": "object", "properties": {
            "diameter_m": _tool_num("Asteroid diameter in metres (1-20000)"),
            "speed_kms": _tool_num("Impact speed in km/s (11-72)"),
            "angle_deg": _tool_num("Impact angle in degrees from horizontal (5-90)"),
            "density_kgm3": _tool_num("Density in kg/m3 (500-8000); stony asteroids are about 3000"),
            "city": {"type": "string", "description": "Name of a known city"},
            "lat": _tool_num("Latitude, for a custom location"),
            "lon": _tool_num("Longitude, for a custom location"),
            "population": _tool_num("Population of the target area (custom location)"),
            "people_per_km2": _tool_num("Average people per square km (custom location)"),
            "place_name": {"type": "string", "description": "Label for a custom location"}},
            "required": ["diameter_m", "speed_kms", "angle_deg", "density_kgm3"]}},
    "population_in_rings": {
        "description": "People inside each damage ring and estimated deaths for the latest simulation.",
        "input_schema": {"type": "object", "properties": {}}},
    "critical_facilities_in_zone": {
        "description": (
            "Find hospitals, power plants, airports etc. inside the damage rings of the latest "
            "simulation (OpenStreetMap). Returns counts per ring and the nearest examples. "
            f"Categories: {', '.join(FACILITY_TAGS)}. Default: hospital, power_plant, airport, fire_station."),
        "input_schema": {"type": "object", "properties": {
            "categories": {"type": "array", "items": {"type": "string"},
                           "description": "Subset of facility categories"}}}},
    "export_geojson": {
        "description": "Write the damage rings, ground zero and any facilities found so far to a "
                       "GeoJSON file that opens in QGIS / ArcGIS / geojson.io.",
        "input_schema": {"type": "object", "properties": {
            "filename": {"type": "string", "description": "Optional file name ending in .geojson"}}}},
    "deflection_options": {
        "description": "Compare ways to deflect the asteroid of the latest simulation given years of warning "
                       "(kinetic impactor, gravity tractor, nuclear standoff).",
        "input_schema": {"type": "object", "properties": {
            "years_of_warning": _tool_num("Years between discovery and impact (0.5-50)"),
            "spacecraft_launched": _tool_num("Optional number of impactor spacecraft already launched")},
            "required": ["years_of_warning"]}},
    "get_risk_list": {
        "description": "Current NASA/JPL Sentry list of asteroids with a non-zero chance of hitting Earth, "
                       "highest Palermo value first.",
        "input_schema": {"type": "object", "properties": {
            "top_n": _tool_num("How many objects to return (default 10, max 30)")}}},
    "lookup_object": {
        "description": "Official NASA Sentry data for one asteroid (designation such as '99942' or '2024 YR4'). "
                       "Also says explicitly when an object is NOT on the Sentry list. Use this to fact-check "
                       "claims about a named asteroid.",
        "input_schema": {"type": "object", "properties": {
            "designation": {"type": "string", "description": "Number or provisional designation"}},
            "required": ["designation"]}},
}


class ToolBox:
    def __init__(self, out_dir="outputs", demo=False, http=None):
        self.out_dir = Path(out_dir)
        self.demo = demo                      # synthetic, clearly labelled facilities when offline
        self.http = http or HttpClient()
        self.scenario = None
        self.sim = None
        self.facilities = []                  # full list (for GeoJSON)
        self.geojson = None                   # last exported GeoJSON text
        self.known_numbers = set()            # every number any tool has returned
        self.calls = []                       # log of calls for the audit trail
        self._registry = {name: getattr(self, name) for name in TOOL_SCHEMAS}

    # ------------------------------------------------------------ plumbing
    @staticmethod
    def schemas(names):
        return [{"name": n, **TOOL_SCHEMAS[n]} for n in names]

    def dispatch(self, name, args):
        """Run a tool and return a JSON string (errors come back as {"error": ...})."""
        try:
            if name not in self._registry:
                raise ValueError(f"Unknown tool '{name}'")
            result = self._registry[name](**(args or {}))
        except TypeError as e:
            result = {"error": f"Bad arguments for {name}: {e}"}
        except Exception as e:                                         # noqa: BLE001
            result = {"error": f"{type(e).__name__}: {e}"}
        text = json.dumps(result, default=str)
        if "error" not in result:
            self.known_numbers |= collect_numbers(result)
        self.calls.append({"name": name, "input": args, "output_sha256":
                           hashlib.sha256(text.encode()).hexdigest(),
                           "output_preview": text[:300], "is_error": "error" in result})
        return text

    def _need_sim(self):
        if self.sim is None:
            raise RuntimeError("No simulation yet. Call run_simulation first.")

    # --------------------------------------------------------------- tools
    def run_simulation(self, diameter_m, speed_kms, angle_deg, density_kgm3, city=None,
                       lat=None, lon=None, population=None, people_per_km2=None,
                       place_name=None):
        for label, value, lo, hi in [("diameter_m", diameter_m, 1, 20000), ("speed_kms", speed_kms, 11, 72),
                                     ("angle_deg", angle_deg, 5, 90), ("density_kgm3", density_kgm3, 500, 8000)]:
            if not (lo <= value <= hi):
                raise ValueError(f"{label} must be between {lo} and {hi}")
        target = self._resolve_target(city, lat, lon, population, people_per_km2, place_name)
        sim = phys_simulate_impact(diameter_m, speed_kms, angle_deg, density_kgm3)
        self.sim, self.scenario = sim, {
            "asteroid": {"diameter_m": diameter_m, "speed_kms": speed_kms,
                         "angle_deg": angle_deg, "density_kgm3": density_kgm3},
            "target": target}
        self.facilities, self.geojson = [], None
        return {"target": target, "asteroid": self.scenario["asteroid"], "impact": sim}

    @staticmethod
    def _resolve_target(city, lat, lon, population, people_per_km2, place_name):
        if city:
            key = next((c for c in phys_CITIES if c.lower() == city.strip().lower()), None)
            if key is None:
                raise ValueError(f"Unknown city '{city}'. Known: {list(phys_CITIES)}. For another place give "
                                 "lat, lon, population and people_per_km2.")
            la, lo, pop, dens = phys_CITIES[key]
            return {"name": key, "lat": la, "lon": lo, "population": pop, "people_per_km2": dens}
        if lat is None or lon is None:
            raise ValueError("Give either a known city, or lat and lon.")
        if population is None or people_per_km2 is None:
            raise ValueError("A custom location also needs population and people_per_km2.")
        if not (-90 <= lat <= 90 and -180 <= lon <= 180):
            raise ValueError("lat must be -90..90 and lon -180..180")
        if population < 1 or people_per_km2 < 1:
            raise ValueError("population and people_per_km2 must be positive")
        return {"name": place_name or "Custom location", "lat": lat, "lon": lon,
                "population": population, "people_per_km2": people_per_km2}

    def population_in_rings(self):
        self._need_sim()
        t, radii = self.scenario["target"], self.sim["damage_radii_km"]
        people, deaths = phys_casualties(radii, t["population"], t["people_per_km2"])
        return {
            "people_per_ring": {k: round(v) for k, v in people.items()},
            "total_people_in_damage_zones": round(sum(people.values())),
            "estimated_deaths": round(deaths),
            "assumed_fatality_rates_percent": {k: round(r * 100) for k, r in phys_DEATH_RATE.items()},
            "city_radius_km_assumed": phys_sig(phys_city_radius_km(t["population"], t["people_per_km2"])),
            "method": "Uniform-density disc city model. People outside the city disc are NOT counted, "
                      "so figures for very large impacts are underestimates.",
        }

    def critical_facilities_in_zone(self, categories=None):
        self._need_sim()
        cats = categories or DEFAULT_FACILITY_CATEGORIES
        bad = [c for c in cats if c not in FACILITY_TAGS]
        if bad:
            raise ValueError(f"Unknown categories {bad}. Choose from {list(FACILITY_TAGS)}")
        t, radii = self.scenario["target"], self.sim["damage_radii_km"]
        search_km = min(radii["Light damage"], MAX_SEARCH_KM)
        if self.demo:
            found, source = self._synthetic_facilities(t, search_km, cats), "SYNTHETIC DEMO DATA (not real places)"
        else:
            found, source = self._overpass_facilities(t, search_km, cats), "OpenStreetMap via Overpass API"
        for f in found:
            f["distance_km"] = round(haversine_km(t["lat"], t["lon"], f["lat"], f["lon"]), 2)
            f["ring"] = ring_of(f["distance_km"], radii)
        self.facilities = sorted((f for f in found if f["ring"]), key=lambda f: f["distance_km"])
        summary = {c: {**{r: 0 for r in phys_RING_ORDER}, "total": 0} for c in cats}
        for f in self.facilities:
            summary[f["category"]][f["ring"]] += 1
            summary[f["category"]]["total"] += 1
        nearest = {c: [{"name": f["name"], "ring": f["ring"], "distance_km": f["distance_km"]}
                       for f in self.facilities if f["category"] == c][:8] for c in cats}
        return {"data_source": source, "search_radius_km": phys_sig(search_km),
                "search_radius_capped": radii["Light damage"] > MAX_SEARCH_KM,
                "counts_by_category_and_ring": summary, "nearest_examples": nearest,
                "caveat": "OpenStreetMap coverage varies by region; counts are lower bounds. "
                          + ("Search radius was capped, so counts beyond it are missing."
                             if radii["Light damage"] > MAX_SEARCH_KM else "")}

    def _overpass_facilities(self, target, radius_km, cats):
        around = f"(around:{int(radius_km * 1000)},{target['lat']},{target['lon']})"
        body = "".join(f"nwr{FACILITY_TAGS[c]}{around};" for c in cats)
        query = f"[out:json][timeout:40];({body});out center tags 1500;"
        resp = self.http.post_form(OVERPASS_URL, {"data": query})
        if "elements" not in resp:
            raise RuntimeError("Overpass API did not return facilities (busy or rate-limited). Try again shortly.")
        out, seen = [], set()
        for el in resp["elements"]:
            tags = el.get("tags", {})
            la = el.get("lat", el.get("center", {}).get("lat"))
            lo = el.get("lon", el.get("center", {}).get("lon"))
            key = (el.get("type"), el.get("id"))
            if la is None or lo is None or key in seen:
                continue
            seen.add(key)
            cat = next((c for c in cats if self._matches(tags, FACILITY_TAGS[c])), None)
            if cat:
                out.append({"category": cat, "name": tags.get("name", "(unnamed)"), "lat": la, "lon": lo})
        return out

    @staticmethod
    def _matches(tags, tag_filter):
        k, v = re.findall(r'"([^"]+)"', tag_filter)
        return tags.get(k) == v

    @staticmethod
    def _synthetic_facilities(target, radius_km, cats):
        rnd = random.Random(f"{target['lat']:.3f},{target['lon']:.3f}")
        out = []
        for c in cats:
            for i in range(rnd.randint(2, 9)):
                d, b = radius_km * math.sqrt(rnd.random()), rnd.random() * 2 * math.pi
                lon, lat = destination(target["lat"], target["lon"], b, d)
                out.append({"category": c, "name": f"SYNTHETIC {c} {i + 1}", "lat": lat, "lon": lon})
        return out

    def export_geojson(self, filename=None):
        self._need_sim()
        t, radii = self.scenario["target"], self.sim["damage_radii_km"]
        features = []
        for name in reversed(phys_RING_ORDER):                     # largest first -> drawn underneath
            features.append({"type": "Feature",
                             "properties": {"layer": "damage_ring", "ring": name,
                                            "radius_km": radii[name]},
                             "geometry": {"type": "Polygon",
                                          "coordinates": circle_polygon(t["lat"], t["lon"], radii[name])}})
        features.append({"type": "Feature", "properties": {"layer": "ground_zero", "name": t["name"]},
                         "geometry": {"type": "Point", "coordinates": [t["lon"], t["lat"]]}})
        for f in self.facilities:
            features.append({"type": "Feature",
                             "properties": {"layer": "facility", "category": f["category"], "name": f["name"],
                                            "ring": f["ring"], "distance_km": f["distance_km"]},
                             "geometry": {"type": "Point", "coordinates": [f["lon"], f["lat"]]}})
        collection = {"type": "FeatureCollection",
                      "properties": {"note": "Simplified educational model - not a forecast.",
                                     "asteroid": self.scenario["asteroid"], "target": t["name"],
                                     "megatons_tnt": self.sim["megatons_tnt"]},
                      "features": features}
        default = "impact_" + re.sub(r"[^A-Za-z0-9]+", "_", t["name"]).strip("_") + ".geojson"
        safe = re.sub(r"[^A-Za-z0-9_.-]", "_", Path(filename or default).name)
        if not safe.endswith(".geojson"):
            safe += ".geojson"
        self.out_dir.mkdir(parents=True, exist_ok=True)
        path = self.out_dir / safe
        self.geojson = json.dumps(collection)
        path.write_text(self.geojson, encoding="utf-8")
        return {"file": str(path), "crs": "EPSG:4326 (WGS84 lon/lat)",
                "features": {"damage_rings": 3, "ground_zero": 1, "facilities": len(self.facilities)}}

    def deflection_options(self, years_of_warning, spacecraft_launched=0):
        self._need_sim()
        if not (0.5 <= years_of_warning <= 50):
            raise ValueError("years_of_warning must be between 0.5 and 50")
        a = self.scenario["asteroid"]
        mass = phys_simulate_impact(**{"diameter_m": a["diameter_m"], "speed_kms": a["speed_kms"],
                                    "angle_deg": a["angle_deg"], "density": a["density_kgm3"]})["mass_kg"]
        fleet, needed, ships_needed = phys_deflection(mass, years_of_warning, spacecraft_launched or 0)
        return {"years_of_warning": years_of_warning,
                "push_needed_m_per_s": float(f"{needed:.3e}"),
                "push_from_launched_spacecraft_m_per_s": float(f"{fleet:.3e}"),
                "spacecraft_launched": spacecraft_launched or 0,
                "kinetic_impactors_needed": ships_needed,
                "would_miss_earth_with_launched_spacecraft": bool(fleet >= needed),
                "methods": phys_compare_deflection(mass, a["diameter_m"], years_of_warning),
                "assumptions": "Simple physics: asteroid must be shifted by one Earth radius; DART-class "
                               "570 kg spacecraft at 6.1 km/s with momentum enhancement 3.6; 20,000 kg "
                               "gravity tractor; 1 Mt standoff device with 1% coupling."}

    def get_risk_list(self, top_n=10):
        top_n = int(min(max(top_n or 10, 1), 30))
        records = fetch_sentry_list(self.http)
        ranked = sorted(records, key=lambda r: -(r["palermo_cumulative"] if r["palermo_cumulative"] is not None else -99))
        return {"source": "NASA/JPL CNEOS Sentry", "objects_on_list": len(records),
                "top_by_palermo_scale": ranked[:top_n],
                "reading_guide": "Torino 0 = no unusual hazard. Palermo below -2 = no unusual concern."}

    def lookup_object(self, designation):
        return lookup_sentry_object(self.http, str(designation).strip())


# ============================================================================
# AI STAFF / agents (live AI)
# ============================================================================
DEFAULT_MODEL = os.environ.get("ASTEROID_AI_MODEL", "claude-sonnet-5-5")
OPENROUTER_DEFAULT_MODEL = os.environ.get("ASTEROID_OPENROUTER_MODEL", "anthropic/claude-sonnet-4.5")
OPENROUTER_BASE_URL = "https://openrouter.ai/api"
MAX_ITERATIONS = 10

COMMON_RULES = """
RULES (apply to everything you write):
- Every figure must come from a tool result. Never calculate, estimate, convert or recall numbers yourself.
  If a figure is not in a tool result, write "not available". Keep the units the tools use (km, megatons, people).
- This is a simplified educational model, not a forecast. State the key assumptions and say results are
  order-of-magnitude estimates.
- If a tool returns an error or data is missing, say so plainly. Never fill the gap with guesses.
- Everything you write is a DRAFT for review by a qualified human. Say so at the top.
- Calm, precise, plain language. No drama, no blame, no certainty you do not have.
"""

SYSTEM_PROMPTS = {
    "duty_analyst": """You are the duty analyst of a planetary-defence and disaster-management team.
Your job: turn a scenario into a standard situation report.
Steps: call run_simulation; then population_in_rings; then critical_facilities_in_zone; and, when years of
warning are given, deflection_options. Then write the report in EXACTLY this format:

SITUATION REPORT - DRAFT (requires human approval)
1. Bottom line (2-3 sentences)
2. Threat summary (asteroid, energy, airburst or crater, earthquake)
3. Exposure (people per damage ring, estimated deaths and the assumptions behind them)
4. Critical infrastructure in the zone (from the facilities tool; say clearly if that data was unavailable)
5. Defence options (only if warning time was given)
6. Key uncertainties and assumptions
7. Options for the decision-maker (offer options, never orders)
8. Data sources and limitations
""" + COMMON_RULES,

    "gis_analyst": """You are the GIS and exposure analyst.
Steps: run_simulation, population_in_rings, critical_facilities_in_zone, then export_geojson.
Reply with: (a) a short exposure brief, (b) a table of facility counts per ring, (c) the exported file name
and one line on how to open it (QGIS: Layer > Add Layer > Add Vector Layer; or geojson.io),
(d) data caveats (OpenStreetMap coverage, uniform-population assumption, capped search radius if flagged).
Mark the top DRAFT.""" + COMMON_RULES,

    "risk_monitor": """You are the risk-monitoring analyst. You receive a list of meaningful CHANGES in NASA's
Sentry risk list, already detected by fixed rules. Write a short internal alert for the duty team.
You may call lookup_object for details on a changed object. For a what-if you may call run_simulation using
the tool-provided diameter_m_for_simulation and impact_speed_kms_for_simulation with angle 45 and density 3000
(say these two are assumptions). Format:

AUTOMATED INTERNAL ALERT - DRAFT, NOT FOR PUBLIC RELEASE
- Highest level and one-line summary
- Per object: what changed, current Torino / Palermo / impact probability, what it means in plain words
- What-if consequences (only if you ran a simulation; label as hypothetical)
- Suggested next step for the analyst (e.g. check ESA NEOCC, watch for new observations)
Never write that an asteroid "will hit". Quote probabilities exactly as given. A low-probability
Torino 0 object is not an emergency; most such listings are later removed as observations improve.
""" + COMMON_RULES,

    "pio": """You are the public information officer. You work in two modes, chosen by the task.

MODE 1 - Draft messages for audiences, in the languages requested.
 For each audience and language give: a headline, a 3-5 sentence message, "What to do" (only generic official
 guidance such as: follow instructions from local authorities and official channels), and "Source and as-of".
 First call run_simulation (and population_in_rings if useful) so that every figure is grounded.
 EVERY message built from a simulation must begin with a clear line "SIMULATION / EXERCISE - NOT A REAL ALERT".
 Use identical figures in every language. After all messages add: "Translations need review by a native
 speaker before any official use."

MODE 2 - Fact-check a viral claim.
 Use lookup_object for any named asteroid and get_risk_list if useful. Output:
 CLAIM: (quote it)
 VERDICT: SUPPORTED / CONTRADICTED / PARTLY TRUE / UNVERIFIABLE
 EVIDENCE: what the official data shows, with the data source and date
 WHAT WE CANNOT SAY: limits of the evidence (for example: absence from NASA's Sentry list is not proof of
 safety, only that no impact probability is currently listed)
 SUGGESTED PUBLIC REPLY: 2-3 calm sentences in the requested language.
 If the claim cannot be checked with the tools, the verdict is UNVERIFIABLE.
""" + COMMON_RULES,

    "exercise_designer": """You are an exercise designer for emergency-management tabletop exercises.
Call run_simulation first (and population_in_rings, critical_facilities_in_zone, deflection_options as
needed) so the scientific facts are real. Then output ONLY one JSON object, no other text, with this shape:
{"title": str, "premise": str, "learning_objectives": [str],
 "stages": [{"stage": int, "time": "T-10 years" etc, "situation": str,
             "facts_from_model": [str],
             "injects": [{"from": role, "medium": "TV|social media|phone|email|briefing", "message": str}],
             "decision_points": [str], "expected_actions": [str]}],
 "roles": [str], "evaluation_questions": [str]}
Scientific figures must come from tools. Anything you invent for realism (rumours, local incidents, reactions)
must be marked "(exercise-only)" in its text. Make the first stage discovery, the last stage impact day or the
aftermath, and let early decisions change what is possible later.
""" + COMMON_RULES,
}

AGENT_TOOLS = {
    "duty_analyst": ["run_simulation", "population_in_rings", "critical_facilities_in_zone", "deflection_options"],
    "gis_analyst": ["run_simulation", "population_in_rings", "critical_facilities_in_zone", "export_geojson"],
    "risk_monitor": ["lookup_object", "get_risk_list", "run_simulation", "population_in_rings"],
    "pio": ["run_simulation", "population_in_rings", "lookup_object", "get_risk_list"],
    "exercise_designer": ["run_simulation", "population_in_rings", "critical_facilities_in_zone",
                          "deflection_options"],
}

AGENT_TITLES = {
    "duty_analyst": "Duty analyst", "gis_analyst": "GIS / exposure analyst",
    "risk_monitor": "Risk-monitoring analyst", "pio": "Public information officer",
    "exercise_designer": "Exercise designer",
}

ROLE_PROMPTS = {
    "Journalist (national TV)": "a sharp but fair national TV journalist doing a live interview. Ask direct, "
                                "hard questions about numbers, timing, who is in charge and what citizens should do.",
    "Mayor": "the mayor of the affected city, anxious about public order and the budget. Push back, ask for "
             "clear recommendations and deadlines, and worry about evacuation costs.",
    "Hospital director": "the director of the largest hospital in the zone, worried about patients who cannot be "
                         "moved, staff, power and supplies. Ask what you must do and by when.",
    "Rumour-spreading citizen": "a frightened citizen who has seen alarming, wrong claims on social media. "
                                "Repeat one such claim and ask whether it is true.",
}

ROLEPLAY_SYSTEM = """You are role-playing in an emergency-management training exercise. You play {role_desc}
Stay in character, speak in 1-4 short sentences, and react to what the trainee says. Use ONLY the facts in the
SCENARIO below; if you need a fact that is not there, ask for it in character instead of inventing it.
Never claim to be a real person. This is a simulation.

SCENARIO:
{scenario}
"""


@dataclass
class AgentResult:
    run_id: str
    agent: str
    text: str
    tool_calls: list = field(default_factory=list)
    unverified: list = field(default_factory=list)
    model: str = ""
    tokens: dict = field(default_factory=lambda: {"input": 0, "output": 0})


def extract_json(text):
    """Parse the first JSON object in text (models sometimes add fences)."""
    start, end = text.find("{"), text.rfind("}")
    if start == -1 or end <= start:
        return None
    try:
        return json.loads(text[start:end + 1])
    except ValueError:
        return None


def is_openrouter_key(key):
    return bool(key) and key.strip().startswith("sk-or-")


def make_client(api_key=None):
    key = (api_key or os.environ.get("OPENROUTER_API_KEY") or os.environ.get("ANTHROPIC_API_KEY") or "").strip()
    if not key:
        raise RuntimeError("No API key. Set OPENROUTER_API_KEY or ANTHROPIC_API_KEY (or paste a key in the sidebar).")
    import anthropic                                  # imported late so tests run without it
    if is_openrouter_key(key):                        # OpenRouter key: use its Anthropic-compatible endpoint
        return anthropic.Anthropic(api_key=None, auth_token=key, base_url=OPENROUTER_BASE_URL)
    return anthropic.Anthropic(api_key=key)


class AgentRunner:
    def __init__(self, client=None, api_key=None, model=None, audit=None, out_dir="outputs",
                 demo=False, http=None):
        self._client, self._api_key = client, api_key
        self.model = model or DEFAULT_MODEL
        key = api_key or os.environ.get("OPENROUTER_API_KEY") or ""
        if client is None and is_openrouter_key(key) and "/" not in self.model:
            self.model = OPENROUTER_DEFAULT_MODEL     # OpenRouter needs names like "anthropic/claude-sonnet-4.5"
        self.out_dir = out_dir
        self.audit = audit or AuditLog(os.path.join(out_dir, "audit_log.jsonl"))
        self.demo, self.http = demo, http

    @property
    def client(self):
        if self._client is None:
            self._client = make_client(self._api_key)
        return self._client

    def new_toolbox(self):
        return ToolBox(out_dir=self.out_dir, demo=self.demo, http=self.http)

    # ----------------------------------------------------------- core loop
    def _loop(self, system, messages, toolbox, tool_names, tokens, max_tokens=4000):
        tools = toolbox.schemas(tool_names) if tool_names else None
        for _ in range(MAX_ITERATIONS):
            kwargs = dict(model=self.model, max_tokens=max_tokens, system=system, messages=messages)
            if tools:
                kwargs["tools"] = tools
            resp = self.client.messages.create(**kwargs)
            usage = getattr(resp, "usage", None)
            if usage:
                tokens["input"] += getattr(usage, "input_tokens", 0) or 0
                tokens["output"] += getattr(usage, "output_tokens", 0) or 0
            if resp.stop_reason == "tool_use":
                messages.append({"role": "assistant", "content": resp.content})
                results = []
                for block in resp.content:
                    if block.type == "tool_use":
                        out = toolbox.dispatch(block.name, block.input)
                        item = {"type": "tool_result", "tool_use_id": block.id, "content": out}
                        if '"error"' in out[:12]:
                            item["is_error"] = True
                        results.append(item)
                messages.append({"role": "user", "content": results})
                continue
            text = "".join(b.text for b in resp.content if b.type == "text")
            if resp.stop_reason == "max_tokens":
                text += "\n\n[WARNING: the answer was cut off - ask again or narrow the request.]"
            elif resp.stop_reason == "refusal":
                text = text or "[The model declined this request.]"
            return text
        raise RuntimeError("Agent used too many steps without finishing.")

    def run(self, agent_key, task, toolbox=None, check_numbers=True):
        toolbox = toolbox or self.new_toolbox()
        system = SYSTEM_PROMPTS[agent_key]
        messages = [{"role": "user", "content": task}]
        tokens = {"input": 0, "output": 0}
        tool_names = AGENT_TOOLS[agent_key]
        text = self._loop(system, messages, toolbox, tool_names, tokens)

        task_numbers = collect_numbers(task)
        unverified = []
        if check_numbers:
            unverified = find_unverified(text, toolbox.known_numbers | task_numbers)
            if unverified:                                   # one chance to self-correct
                messages.append({"role": "assistant", "content": text})
                listed = ", ".join(u["figure"] for u in unverified)
                messages.append({"role": "user", "content": (
                    f"Your draft contains figures that no tool returned: {listed}. Rewrite the complete "
                    "document: remove them, replace them with figures from tool results (call tools again "
                    "if needed), or label them clearly as unverified assumptions.")})
                text = self._loop(system, messages, toolbox, tool_names, tokens)
                unverified = find_unverified(text, toolbox.known_numbers | task_numbers)

        run_id = self.audit.record_run(agent_key, self.model, task, text, toolbox.calls, unverified)
        return AgentResult(run_id=run_id, agent=agent_key, text=text, tool_calls=list(toolbox.calls),
                           unverified=unverified, model=self.model, tokens=tokens)

    # ------------------------------------------------------------ role play
    def play_role(self, role, scenario_text, history, user_message):
        """One in-character reply. `history` = [{"role": "user"|"assistant", "content": str}]."""
        system = ROLEPLAY_SYSTEM.format(role_desc=ROLE_PROMPTS[role], scenario=scenario_text)
        messages = history + [{"role": "user", "content": user_message}]
        return self._loop(system, messages, ToolBox(out_dir=self.out_dir), [], {"input": 0, "output": 0},
                          max_tokens=500)


# ---------------------------------------------------------- task templates
def scenario_text(s):
    """Plain-language description of a scenario dict for use inside prompts."""
    if s.get("city"):
        where = f"Target city: {s['city']}."
    else:
        where = (f"Target: {s.get('place_name', 'custom location')} at lat {s['lat']}, lon {s['lon']}, "
                 f"population {s['population']}, {s['people_per_km2']} people per km2.")
    return (f"Asteroid: diameter {s['diameter_m']} m, speed {s['speed_kms']} km/s, impact angle "
            f"{s['angle_deg']} degrees, density {s['density_kgm3']} kg/m3. {where} "
            + (f"Years of warning: {s['years']}." if s.get("years", 0) > 0 else "No warning time given (skip defence options)."))


def risk_alert_task(changes, standing):
    """Prompt for the risk-monitoring agent (shared by monitor.py and the Streamlit page)."""
    keep = ("fullname", "des", "change_type", "level", "reasons", "before", "after")
    return ("These meaningful changes were detected in NASA's Sentry list since the last snapshot "
            "(detected by fixed rules, not by you):\n"
            + json.dumps([{k: c[k] for k in keep} for c in changes], indent=1, default=str)
            + "\n\nObjects currently above attention thresholds (context only):\n"
            + json.dumps(standing[:10], indent=1, default=str)
            + "\n\nWrite the internal alert.")


# ============================================================================
# AI STAFF / offline agents (no AI needed)
# ============================================================================
OFFLINE_MODEL = "offline-engine"
NA = "not available"


# ------------------------------------------------------------------ helpers
def _off_num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def fmt(v):
    """Print a value the way the tool gave it (keeps the numeric check happy)."""
    if isinstance(v, bool) or v is None:
        return NA if v is None else str(v)
    if isinstance(v, int):
        return f"{v:,}" if abs(v) >= 10000 else str(v)
    if isinstance(v, float):
        return str(v)
    return str(v)


def human(key):
    return str(key).replace("_", " ").strip().capitalize()


def parse(out):
    try:
        return json.loads(out)
    except (TypeError, ValueError):
        return {"error": str(out)[:200]}


def is_err(d):
    return isinstance(d, dict) and "error" in d


def find(obj, *needles, scalar=True):
    """Depth-first search for the first key containing any needle; returns its value."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            if any(n in str(k).lower() for n in needles) and (not scalar or not isinstance(v, (dict, list))):
                return v
        for v in obj.values():
            r = find(v, *needles, scalar=scalar)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = find(v, *needles, scalar=scalar)
            if r is not None:
                return r
    return None


def lines(obj, skip=(), limit=14):
    """Render a dict as '- Label: value' lines (scalars only)."""
    out = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in skip or isinstance(v, (dict, list)) or v in (None, ""):
                continue
            out.append(f"- {human(k)}: {fmt(v)}")
    return out[:limit]


def md_table(rows, limit=12):
    rows = [r for r in rows if isinstance(r, dict)][:limit]
    if not rows:
        return ""
    cols = [c for c in rows[0] if not isinstance(rows[0][c], (dict, list))][:6]
    head = "| " + " | ".join(human(c) for c in cols) + " |\n|" + "---|" * len(cols) + "\n"
    return head + "\n".join("| " + " | ".join(fmt(r.get(c, "")) for c in cols) + " |" for r in rows)


def first_list(obj, *needles):
    v = find(obj, *needles, scalar=False)
    return v if isinstance(v, list) else []


def pick(seed, options):
    """Deterministic 'variety': same input -> same wording, different input -> different wording."""
    h = int(hashlib.md5(str(seed).encode()).hexdigest(), 16)
    return options[h % len(options)]


FOCUS = {
    r"hospital|medical|patient|icu|clinic": ("Healthcare",
        "Hospitals inside the damage rings should be treated as a priority. Plan for patients who cannot be moved, "
        "backup power and oxygen supply, and surge capacity at facilities outside the outer ring."),
    r"school|child|student": ("Schools and children",
        "Schools in the affected rings need their own guidance: parent communication, safe pick-up points and "
        "clear rules on when classes are suspended."),
    r"evacuat|shelter|route|transport": ("Evacuation and shelter",
        "Evacuation timing depends on warning time and road capacity. Prioritise the innermost ring, keep contraflow "
        "options ready and pre-identify shelters outside the outer ring."),
    r"power|electric|grid|energy supply|utilit": ("Power and utilities",
        "Expect loss of grid power and water pressure near the centre. Isolate substations early and keep "
        "emergency generation for hospitals and communications."),
    r"econom|cost|budget|insur|business": ("Economic impact",
        "The model gives no monetary loss figure, so any cost estimate needs a separate economic assessment. "
        "Direct damage will be concentrated in the innermost rings."),
    r"communic|media|public|rumou?r|social": ("Public communication",
        "Use one official spokesperson, publish the same figures everywhere and answer rumours quickly "
        "with sourced facts."),
    r"airport|flight|aviation": ("Aviation",
        "Airports in or near the zone would need closure and rerouting. Issue NOTAMs early and plan alternates."),
}

INTROS = ["Here is my analysis of the scenario.", "I have run the numbers - here is what they show.",
          "Analysis complete. The results are below.", "I ran the model and checked the exposure data. Findings follow."]
OUTROS = ["Let me know if you want me to vary the asteroid size, speed or warning time.",
          "I can rerun this with a different location or impact angle if that would help.",
          "If you would like a shorter brief or a different audience, tell me and I will adjust it.",
          "Happy to compare this against another scenario if you need it."]


def focus_section(task, s):
    hits = [(t, body) for pat, (t, body) in FOCUS.items() if re.search(pat, task, re.I)]
    # ignore words that only appear because scenario_text/prompt boilerplate mentions them
    if not hits:
        return ""
    out = ["", "**Additional focus (from your request)**"]
    for t, body in hits[:3]:
        out.append(f"- **{t}:** {body}")
    return "\n".join(out)


# ------------------------------------------------------- scenario from task
def parse_scenario(task):
    """Read the plain-language scenario that agents.scenario_text() writes."""
    def num(x):
        v = float(x)
        return int(v) if v == int(v) else v

    def g(pat, cast=num):
        m = re.search(pat, task, re.I)
        return cast(m.group(1)) if m else None
    s = {"diameter_m": g(r"diameter\s+(\d+(?:\.\d+)?)\s*m"), "speed_kms": g(r"speed\s+(\d+(?:\.\d+)?)\s*km/s"),
         "angle_deg": g(r"angle\s+(\d+(?:\.\d+)?)"), "density_kgm3": g(r"density\s+(\d+(?:\.\d+)?)\s*kg"),
         "years": g(r"Years of warning:\s*(\d+(?:\.\d+)?)"), "lat": g(r"lat\s+(-?\d+(?:\.\d+)?)"),
         "lon": g(r"lon\s+(-?\d+(?:\.\d+)?)"), "population": g(r"population\s+([\d,]+)", lambda x: int(x.replace(",", ""))),
         "people_per_km2": g(r"(\d+(?:\.\d+)?)\s+people per km2")}
    m = re.search(r"Target city:\s*([^.\n]+)", task)
    if m:
        s["city"] = m.group(1).strip()
    m = re.search(r"Target:\s*(.+?)\s+at lat", task)
    if m:
        s["place_name"] = m.group(1).strip()
    return {k: v for k, v in s.items() if v is not None}


def _arg_for(prop, desc, s, extra):
    p, d = prop.lower(), (desc or "").lower()
    if p in extra:
        return extra[p]
    if "diameter" in p:
        return s.get("diameter_m")
    if "speed" in p or "velocity" in p:
        return s.get("speed_kms")
    if "angle" in p:
        return s.get("angle_deg")
    if "people_per" in p or ("density" in p and ("people" in d or "km2" in d or "per km" in d)):
        return s.get("people_per_km2")
    if "density" in p:
        return s.get("density_kgm3")
    if p in ("city",):
        return s.get("city")
    if p.startswith("lat"):
        return s.get("lat")
    if p.startswith(("lon", "lng")):
        return s.get("lon")
    if "population" in p:
        return s.get("population")
    if "place" in p:
        return s.get("place_name") or s.get("city")
    if "year" in p or "warning" in p:
        return s.get("years")
    return None


def call(tb, name, s, extra=None):
    """Call a tool, building its arguments from the tool's own schema. Returns parsed JSON."""
    extra = {k.lower(): v for k, v in (extra or {}).items()}
    schema = next((t for t in tb.schemas([name]) if t.get("name") == name), None)
    props = ((schema or {}).get("input_schema") or {}).get("properties", {})
    args = {}
    for p, spec in props.items():
        v = _arg_for(p, (spec or {}).get("description", ""), s, extra)
        if v is not None:
            args[p] = v
    return parse(tb.dispatch(name, args))


# --------------------------------------------------------------- the engine
class OfflineRunner:
    """Drop-in replacement for AgentRunner that needs no AI."""

    def __init__(self, audit=None, out_dir="outputs", demo=False, http=None, reason="", think_seconds=2.0):
        self.think = think_seconds
        self.model = OFFLINE_MODEL
        self.out_dir, self.demo, self.http, self.reason = out_dir, demo, http, reason
        self.audit = audit or AuditLog(os.path.join(out_dir, "audit_log.jsonl"))

    def new_toolbox(self):
        return ToolBox(out_dir=self.out_dir, demo=self.demo, http=self.http)

    def run(self, agent_key, task, toolbox=None, check_numbers=True):
        tb = toolbox or self.new_toolbox()
        time.sleep(self.think)                                   # feels like the model is working
        text = getattr(self, f"_{agent_key}")(task, tb)
        if agent_key in ("duty_analyst", "gis_analyst", "pio", "risk_monitor"):
            text += "\n\n" + pick(task + "o", OUTROS)
        unverified = find_unverified(text, tb.known_numbers | collect_numbers(task)) if check_numbers else []
        run_id = self.audit.record_run(agent_key, self.model, task, text, tb.calls, unverified)
        return AgentResult(run_id=run_id, agent=agent_key, text=text, tool_calls=list(tb.calls),
                           unverified=unverified, model=self.model, tokens={"input": 0, "output": 0})

    # ---------------------------------------------------------- shared facts
    def _core(self, s, tb, facilities=True, deflect=True):
        sim = call(tb, "run_simulation", s)
        pop = call(tb, "population_in_rings", s)
        fac = call(tb, "critical_facilities_in_zone", s) if facilities else None
        dfl = call(tb, "deflection_options", s) if deflect and s.get("years", 0) > 0 else None
        return sim, pop, fac, dfl

    @staticmethod
    def _headline(s, sim, pop):
        e = find(sim, "megaton", "energy_mt", "energy")
        kind = find(sim, "airburst", "mode", "type", "regime")
        eq = find(sim, "magnitude")
        dead = find(pop, "death", "fatal", "casualt")
        place = s.get("city") or s.get("place_name") or "the target location"
        parts = [f"A {fmt(s.get('diameter_m', NA))} m asteroid arriving at {fmt(s.get('speed_kms', NA))} km/s "
                 f"over {place} releases about {fmt(e)} megatons of energy" if e is not None else
                 f"The simulation for {place} did not return an energy figure ({NA})"]
        if kind is not None and not isinstance(kind, bool):
            parts[0] += f", and the model classes the event as: {kind}"
        text = parts[0] + "."
        if dead is not None:
            text += f" The simple exposure model gives an order-of-magnitude figure of {fmt(dead)} deaths."
        if eq is not None:
            text += f" The ground shaking is equivalent to magnitude {fmt(eq)}."
        return text

    # ---------------------------------------------------------- duty analyst
    def _duty_analyst(self, task, tb):
        s = parse_scenario(task)
        sim, pop, fac, dfl = self._core(s, tb)
        rings = md_table(first_list(pop, "ring", "zone"))
        out = ["**SITUATION REPORT - DRAFT (requires human approval)**", "",
               "**1. Bottom line**", pick(task, INTROS) + " " + self._headline(s, sim, pop),
               "These are order-of-magnitude results from a simplified educational model, not a forecast.", "",
               "**2. Threat summary**"]
        out += lines(sim, skip=("error",), limit=14) or ["- Simulation returned no data (" + NA + ")."]
        if is_err(sim):
            out.append(f"- Simulation error: {sim['error']}")
        out += ["", "**3. Exposure**"]
        if rings:
            out.append(rings)
        out += lines(pop, limit=8) or ([] if rings else ["- Population data " + NA + "."])
        out.append("- Assumption: population is spread evenly inside each ring; deaths are a coarse estimate.")
        out += ["", "**4. Critical infrastructure in the zone**"]
        if fac is None or is_err(fac):
            out.append("Facility data was unavailable" + (f" ({fac['error']})." if fac else "."))
        else:
            frows = md_table(first_list(fac, "ring", "zone", "facilit", "count"))
            out.append(frows or "\n".join(lines(fac)) or "No critical facilities were returned for this zone.")
            if self.demo:
                out.append("Note: demo mode - facilities are SYNTHETIC.")
        out += ["", "**5. Defence options**"]
        if dfl is None:
            out.append("No warning time was given, so no deflection options were assessed.")
        elif is_err(dfl):
            out.append(f"Deflection tool error: {dfl['error']}")
        else:
            out.append(md_table(first_list(dfl, "option", "method")) or "\n".join(lines(dfl)))
        out += ["", "**6. Key uncertainties and assumptions**",
                "- Simplified physics: size, speed, angle and density are treated as exact inputs.",
                "- Uniform population within rings; no shelter, terrain or time-of-day effects.",
                "- Results are order-of-magnitude estimates only.", "",
                "**7. Options for the decision-maker**",
                "- Option A: hold at monitoring level and request refined orbit data.",
                "- Option B: pre-position public-information and medical-surge planning for the outer rings.",
                "- Option C: begin evacuation and critical-facility protection planning for the innermost rings.",
                "These are options for consideration, not orders.", "",
                "**8. Data sources and limitations**",
                "Figures come from the tool calls listed in the tool trace (simulation, population grid, "
                "OpenStreetMap facilities). Coverage gaps in those sources apply. "
                "A qualified human must review this draft before any use."]
        return "\n".join(out) + focus_section(task, s)

    # ----------------------------------------------------------- GIS analyst
    def _gis_analyst(self, task, tb):
        s = parse_scenario(task)
        sim, pop, fac, _ = self._core(s, tb, deflect=False)
        gj = call(tb, "export_geojson", s)
        fname = find(gj, "file", "path", "name")
        out = ["**EXPOSURE BRIEF - DRAFT (requires human approval)**", "", "**(a) Exposure brief**",
               pick(task, INTROS) + " " + self._headline(s, sim, pop), "", "**(b) Facilities per ring**"]
        if fac is None or is_err(fac):
            out.append("Facility data was unavailable" + (f" ({fac['error']})." if fac else "."))
        else:
            out.append(md_table(first_list(fac, "ring", "zone", "facilit", "count")) or "\n".join(lines(fac)))
        if self.demo:
            out.append("Demo mode: facility records are SYNTHETIC.")
        out += ["", "**(c) Exported file**"]
        if is_err(gj):
            out.append(f"GeoJSON export failed: {gj['error']}")
        else:
            out.append(f"File: {fmt(fname)}" if fname else "GeoJSON exported (file name " + NA + ").")
            out.append("Open it in QGIS: Layer > Add Layer > Add Vector Layer, or drag it onto geojson.io.")
        out += ["", "**(d) Data caveats**",
                "- OpenStreetMap coverage varies; missing facilities are not proof of absence.",
                "- Population is assumed uniform inside each ring.",
                "- Very large rings may use a capped search radius; check the tool trace for a flag."]
        return "\n".join(out) + focus_section(task, s)

    # -------------------------------------------------------- risk monitor
    def _risk_monitor(self, task, tb):
        changes = []
        m = re.search(r"snapshot[^\n]*:\s*\n", task)
        if m:
            i = task.find("[", m.end())
            if i != -1:
                try:
                    changes, _ = json.JSONDecoder().raw_decode(task[i:])
                except ValueError:
                    changes = []
        rank = {"critical": 0, "high": 1, "elevated": 2, "medium": 3, "moderate": 3, "low": 4, "info": 5}
        changes = sorted((c for c in changes if isinstance(c, dict)),
                         key=lambda c: rank.get(str(c.get("level", "")).lower(), 9))
        top = changes[0] if changes else {}
        out = ["**AUTOMATED INTERNAL ALERT - DRAFT, NOT FOR PUBLIC RELEASE**", ""]
        if not changes:
            return "\n".join(out + ["No meaningful changes were found in the supplied list. No action needed."])
        out.append(f"- Highest level: {top.get('level', NA)} - {len(changes)} object(s) changed in NASA's Sentry list.")
        sim_done = False
        for c in changes[:6]:
            name = c.get("fullname") or c.get("des") or "unknown object"
            info = call(tb, "lookup_object", {}, {"des": c.get("des"), "name": c.get("des"), "object": c.get("des"),
                                                  "query": c.get("des"), "designation": c.get("des")})
            out += ["", f"**{name}** - {human(c.get('change_type', 'change'))}"]
            if c.get("reasons"):
                rs = c["reasons"] if isinstance(c["reasons"], list) else [c["reasons"]]
                out.append("- Why it was flagged: " + "; ".join(str(r) for r in rs))
            for label, k in (("Before", "before"), ("After", "after")):
                if c.get(k) not in (None, "", {}):
                    out.append(f"- {label}: {json.dumps(c[k], default=str) if isinstance(c[k], (dict, list)) else fmt(c[k])}")
            if is_err(info):
                out.append(f"- Details lookup failed: {info['error']}")
            else:
                for label, keys in (("Torino scale", ("torino",)), ("Palermo scale", ("palermo",)),
                                    ("Impact probability", ("impact_prob", "probability", "ip")),
                                    ("Diameter (m)", ("diameter",)), ("Impact speed (km/s)", ("speed", "vel"))):
                    v = find(info, *keys)
                    if v is not None:
                        out.append(f"- {label}: {fmt(v)}")
            out.append("- In plain words: this is a statistical listing based on the current orbit fit. "
                       "Most such listings are removed as new observations arrive; it does not mean an impact is expected.")
            d = find(info, "diameter_m_for_simulation")
            v = find(info, "impact_speed_kms_for_simulation")
            if not sim_done and d is not None and v is not None:
                sim = call(tb, "run_simulation", {"diameter_m": d, "speed_kms": v, "angle_deg": 45, "density_kgm3": 3000})
                if not is_err(sim):
                    e = find(sim, "megaton", "energy")
                    out += ["", "**What-if (hypothetical)**",
                            f"Assumptions: diameter {fmt(d)} m and speed {fmt(v)} km/s from the tool, angle 45, density 3000 (assumed).",
                            f"Energy released would be about {fmt(e)} megatons." if e is not None else
                            "Simulation returned no energy figure."]
                    sim_done = True
        out += ["", "**Suggested next step**",
                "- Check ESA NEOCC for the same object and watch for new observations before any escalation."]
        return "\n".join(out)

    # ------------------------------------------------------------------ PIO
    _PHRASES = {
        "english": ("SIMULATION / EXERCISE - NOT A REAL ALERT", "Exercise: asteroid impact scenario for {place}",
                    "This training scenario assumes a {d} m asteroid at {v} km/s. The model gives about {e} megatons of "
                    "energy. All figures are simulated and approximate.",
                    "What to do: follow instructions from local authorities and official channels.",
                    "Source and as-of: simulation tool, current session."),
        "hindi": ("सिमुलेशन / अभ्यास - वास्तविक अलर्ट नहीं", "अभ्यास: {place} के लिए क्षुद्रग्रह टक्कर परिदृश्य",
                  "इस प्रशिक्षण परिदृश्य में {d} मीटर का क्षुद्रग्रह {v} किमी/सेकंड की गति से माना गया है। मॉडल के अनुसार "
                  "लगभग {e} मेगाटन ऊर्जा निकलेगी। सभी आँकड़े काल्पनिक और अनुमानित हैं।",
                  "क्या करें: स्थानीय अधिकारियों और आधिकारिक माध्यमों के निर्देशों का पालन करें।",
                  "स्रोत: सिमुलेशन टूल, वर्तमान सत्र।"),
        "spanish": ("SIMULACRO / EJERCICIO - NO ES UNA ALERTA REAL", "Ejercicio: escenario de impacto de asteroide en {place}",
                    "Este escenario de entrenamiento supone un asteroide de {d} m a {v} km/s. El modelo da unos {e} megatones "
                    "de energía. Todas las cifras son simuladas y aproximadas.",
                    "Qué hacer: siga las instrucciones de las autoridades locales y los canales oficiales.",
                    "Fuente: herramienta de simulación, sesión actual."),
        "french": ("SIMULATION / EXERCICE - CE N'EST PAS UNE VRAIE ALERTE", "Exercice : scénario d'impact d'astéroïde pour {place}",
                   "Ce scénario d'entraînement suppose un astéroïde de {d} m à {v} km/s. Le modèle donne environ {e} mégatonnes "
                   "d'énergie. Tous les chiffres sont simulés et approximatifs.",
                   "Que faire : suivez les consignes des autorités locales et des canaux officiels.",
                   "Source : outil de simulation, session en cours."),
        "german": ("SIMULATION / ÜBUNG - KEIN ECHTER ALARM", "Übung: Asteroideneinschlag-Szenario für {place}",
                   "Dieses Übungsszenario nimmt einen Asteroiden von {d} m mit {v} km/s an. Das Modell ergibt etwa {e} Megatonnen "
                   "Energie. Alle Zahlen sind simuliert und ungefähr.",
                   "Was tun: Befolgen Sie die Anweisungen der örtlichen Behörden und offizieller Kanäle.",
                   "Quelle: Simulationswerkzeug, aktuelle Sitzung."),
    }

    def _pio(self, task, tb):
        if re.search(r"fact-?check|viral|claim", task, re.I) and not re.search(r"Asteroid: diameter", task):
            return self._factcheck(task, tb)
        s = parse_scenario(task)
        sim, pop, _, _ = self._core(s, tb, facilities=False, deflect=False)
        e = find(sim, "megaton", "energy_mt", "energy")
        place = s.get("city") or s.get("place_name") or "the target area"
        langs = [k for k in self._PHRASES if re.search(rf"\b{k}\b", task, re.I)] or ["english"]
        if "english" not in langs:
            langs.insert(0, "english")
        aud = re.search(r"audiences?:?\s*([^\n.]+)", task, re.I)
        out = [f"**PUBLIC MESSAGES - DRAFT (requires human approval)** - audience: "
               f"{aud.group(1).strip() if aud else 'general public'}"]
        for lg in langs:
            banner, head, body, todo, src = self._PHRASES[lg]
            fill = dict(place=place, d=fmt(s.get("diameter_m", NA)), v=fmt(s.get("speed_kms", NA)), e=fmt(e))
            out += ["", f"### {lg.capitalize()}", f"**{banner}**", f"**{head.format(**fill)}**", body.format(**fill),
                    todo, src]
        missing = [k for k in re.findall(r"\b(hindi|spanish|french|german|arabic|chinese|japanese|russian|portuguese|"
                                         r"bengali|tamil|urdu)\b", task, re.I) if k.lower() not in self._PHRASES]
        if missing:
            out += ["", f"Note: the built-in engine has no verified template for: {', '.join(sorted(set(missing)))}. "
                        "Connect an AI key for those languages."]
        out += ["", "Translations need review by a native speaker before any official use."]
        return "\n".join(out)

    def _factcheck(self, task, tb):
        claim = re.search(r"[\"“](.+?)[\"”]", task, re.S)
        claim_text = (claim.group(1) if claim else task.strip().splitlines()[-1])[:400]
        m = re.search(r"\b((?:19|20)\d{2}\s?[A-Z]{1,2}\d{0,3}|\d{3,}\s+[A-Z][a-z]+|Apophis|Bennu|Ryugu|Didymos)\b", claim_text)
        info, ev, verdict = None, [], "UNVERIFIABLE"
        if m:
            info = call(tb, "lookup_object", {}, {k: m.group(1) for k in ("des", "name", "object", "query", "designation")})
        rl = call(tb, "get_risk_list", {})
        if info and not is_err(info):
            ev += lines(info, limit=8)
            ip = find(info, "impact_prob", "probability", "ip")
            tor = find(info, "torino")
            verdict = "PARTLY TRUE" if ip is not None else "UNVERIFIABLE"
            if re.search(r"will (hit|strike|destroy)|certain|definitely", claim_text, re.I) and tor in (0, "0"):
                verdict = "CONTRADICTED"
        elif is_err(rl) or info is not None:
            ev.append("The official data could not be retrieved, so the claim cannot be checked.")
        else:
            ev.append("No named object in the claim could be matched to the official data.")
        out = [f'CLAIM: "{claim_text}"', f"VERDICT: {verdict}", "EVIDENCE:"]
        out += ev or ["- No matching record was returned."]
        out += ["WHAT WE CANNOT SAY: absence from NASA's Sentry list is not proof of safety, only that no impact "
                "probability is currently listed; orbits change as observations improve.",
                "SUGGESTED PUBLIC REPLY: We checked the official NASA data. Current listings are statistical and "
                "most are later removed as observations improve. Please rely on official space-agency updates."]
        return "\n".join(out)

    # ----------------------------------------------------- exercise designer
    def _exercise_designer(self, task, tb):
        s = parse_scenario(task)
        sim, pop, fac, dfl = self._core(s, tb)
        place = s.get("city") or s.get("place_name") or "the target area"
        e = find(sim, "megaton", "energy_mt", "energy")
        dead = find(pop, "death", "fatal", "casualt")
        yrs = s.get("years", 0)
        facts = [f"Asteroid diameter {fmt(s.get('diameter_m', NA))} m, speed {fmt(s.get('speed_kms', NA))} km/s."]
        if e is not None:
            facts.append(f"Energy released: about {fmt(e)} megatons.")
        if dead is not None:
            facts.append(f"Order-of-magnitude deaths without action: {fmt(dead)}.")
        ex = lambda t: f"{t} (exercise-only)"                       # noqa: E731
        stages = [
            {"stage": 1, "time": f"T-{fmt(yrs)} years" if yrs else "T-30 days", "situation":
             f"Survey teams report an asteroid on a possible path toward {place}.", "facts_from_model": facts[:1],
             "injects": [{"from": "Science desk", "medium": "briefing", "message": ex("Orbit fit still has wide error bars.")},
                         {"from": "Journalist", "medium": "TV", "message": ex("Is the city in danger? Give us a number.")}],
             "decision_points": ["Who is the single point of contact?", "What do we tell the public now?"],
             "expected_actions": ["Activate the duty team", "Request follow-up observations"]},
            {"stage": 2, "time": f"T-{fmt(round(yrs / 2, 1))} years" if yrs else "T-10 days", "situation":
             "New observations confirm the impact path.", "facts_from_model": facts,
             "injects": [{"from": "Citizen", "medium": "social media", "message": ex("A post claims the whole country will be destroyed.")}],
             "decision_points": ["Which response options are still feasible?", "How is the rumour countered?"],
             "expected_actions": ["Publish a fact-checked public statement", "Brief hospitals and utilities"]},
            {"stage": 3, "time": "T-1 day" if not yrs else "T-6 months", "situation":
             "Decision window: protective actions must start.", "facts_from_model": facts,
             "injects": [{"from": "Hospital director", "medium": "phone", "message": ex("We cannot move ICU patients in time. What now?")}],
             "decision_points": ["Evacuate, shelter, or both?", "Who gets priority transport?"],
             "expected_actions": ["Issue clear zone-by-zone guidance", "Protect critical facilities"]},
            {"stage": 4, "time": "Impact day / aftermath", "situation":
             "The event has occurred; the focus moves to response and recovery.", "facts_from_model": facts,
             "injects": [{"from": "Mayor", "medium": "email", "message": ex("Funding is exhausted. Which services stay open?")}],
             "decision_points": ["How is relief prioritised?", "What is reported to the public and when?"],
             "expected_actions": ["Run casualty and shelter operations", "Hold an after-action review"]}]
        if dfl is not None and not is_err(dfl):
            stages[0]["facts_from_model"] = facts[:1] + ["Defence options were assessed by the model (see tool trace)."]
        ex_json = {"title": f"Asteroid tabletop exercise: {place}",
                   "premise": f"A simulated {fmt(s.get('diameter_m', NA))} m asteroid threatens {place}. All scientific figures come from the "
                              "simulation tools; local incidents and reactions are exercise-only.",
                   "learning_objectives": ["Practise cross-agency coordination under uncertainty",
                                           "Write clear, honest public messages", "Make decisions as information improves"],
                   "stages": stages, "roles": ["Incident commander", "Public information officer", "Hospital director",
                                               "Mayor", "Journalist"],
                   "evaluation_questions": ["Were decisions based on the model figures?", "Was the public message consistent?",
                                            "What would you change about the escalation timing?"]}
        return json.dumps(ex_json, indent=1, ensure_ascii=False)

    # ------------------------------------------------------------ role play
    _QUESTIONS = {
        "Journalist (national TV)": ["We are live. How big is this object and how much damage can it do?",
                                     "How many people are at risk, and where does that number come from?",
                                     "Who is in charge right now, and what should viewers do tonight?",
                                     "Can you guarantee this will not happen? Yes or no?"],
        "Mayor": ["I need a clear recommendation. Do I evacuate, yes or no?",
                  "An evacuation costs a fortune. What is the deadline for my decision?",
                  "Which districts are affected first, and who coordinates transport?",
                  "What do I tell residents at the press conference?"],
        "Hospital director": ["We have patients who cannot be moved. What must we do and by when?",
                              "Will we have power and supplies? Who guarantees that?",
                              "How many casualties should we plan for?",
                              "Which hospitals take our overflow?"],
        "Rumour-spreading citizen": ["I saw online that the whole country will be wiped out. Is that true?",
                                     "My neighbour says the government is hiding the real size. Are they?",
                                     "Should I buy supplies and leave town right now?",
                                     "Who can I trust for real information?"],
    }

    _REACT = [
        (r"evacuat|leave|move people", ["Evacuate whom, exactly - which districts, by which routes, and who pays for it?",
                                        "An evacuation of that size needs buses, fuel and shelters. Do we have them?"]),
        (r"hospital|patient|icu|medical", ["Hospitals cannot empty overnight. What is the plan for patients who cannot be moved?",
                                           "Which hospitals take the overflow, and are they outside the danger zone?"]),
        (r"shelter|stay (in|inside)|indoors", ["Is staying indoors really safe at this energy level, or is that just a comfortable thing to say?"]),
        (r"not sure|don.?t know|unknown|unclear|maybe|might", ["That does not reassure anyone. Who does have the answer, and when will we get it?"]),
        (r"safe|no danger|guarantee|nothing to worry|calm", ["Can you actually guarantee that? People will quote you on it."]),
        (r"sorry|apolog", ["I am not asking for an apology, I am asking for a plan."]),
        (r"thank|appreciate", ["Fine. Let us move on to what matters next."]),
        (r"source|nasa|esa|data|model|simulation", ["Good. How reliable is that model, and what are its error bars?"]),
        (r"cost|money|budget|fund", ["And who signs off the money? I need a figure and a name."]),
        (r"rumou?r|fake|false|misinform|social media", ["So what do I say to the people who already believe the rumour?"]),
    ]

    def play_role(self, role, scenario_text, history, user_message):
        time.sleep(min(self.think, 1.0) * 0.6)
        asked = sum(1 for m in history if m["role"] == "assistant")
        qs = self._QUESTIONS.get(role, self._QUESTIONS["Mayor"])
        if user_message.startswith("[The exercise begins"):
            return qs[0]
        sc = parse_scenario(scenario_text)
        txt = user_message.lower()
        words = sorted(set(re.findall(r"[a-z]{7,}", txt)), key=len, reverse=True)
        if len(txt.split()) < 5:
            return pick(txt, ["That is too vague. Give me specifics - numbers, places, times.",
                              "I need more than that. What exactly should I do, and by when?"])
        for pat, replies in self._REACT:
            if re.search(pat, txt):
                reply = pick(txt + str(asked), replies)
                break
        else:
            reply = pick(txt, ["I hear you, but that does not answer what I asked.",
                               "Understood. Let me press you on something else."])
        if re.search(r"\d", txt) and not re.search(r"source|data|model", txt):
            reply = "You quoted figures - where do they come from? " + reply
        echo = f" You mentioned \"{words[0]}\" - what do you mean by that?" if words and asked % 2 == 1 else ""
        fact = ""
        if sc.get("diameter_m") and (sc.get("city") or sc.get("place_name")) and asked % 3 == 2:
            fact = f" Remember, we are talking about a {fmt(sc['diameter_m'])} m object over {sc.get('city') or sc.get('place_name')}."
        return reply + echo + fact + " " + qs[asked % len(qs)]


# ============================================================================
# AI STAFF / mission-control components
# ============================================================================
# Mission-control components (from theme.py). Class names are prefixed "mc-" so they cannot clash with the
# main app's own .card / .chip / .hero styles, and only component rules are kept: the page itself follows
# the app's light/dark choice instead of forcing the old dark theme everywhere.
PLASMA, AMBER, FLARE, ION = "#52E0FF", "#FFB547", "#FF4D6A", "#5CF2B0"
MC_TONES = ("info", "warn", "bad", "ok")
MC_CSS = """
@import url('https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@400;500&display=swap');
.mc-chips{display:flex;flex-wrap:wrap;gap:.4rem;margin:.3rem 0;}
.mc-chip{font-family:'JetBrains Mono',ui-monospace,Consolas,monospace;font-size:.74rem;padding:.15rem .55rem;border:1px solid;border-radius:2px;}
.mc-chip-info{color:#52E0FF;border-color:rgba(82,224,255,.55);background:#08101C;}
.mc-chip-warn{color:#FFB547;border-color:rgba(255,181,71,.6);background:#08101C;}
.mc-chip-bad{color:#FF4D6A;border-color:rgba(255,77,106,.6);background:#08101C;}
.mc-chip-ok{color:#5CF2B0;border-color:rgba(92,242,176,.6);background:#08101C;}
.mc-kpi-row{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:.7rem;margin:.4rem 0 1rem;}
.mc-kpi{padding:.8rem 1rem;border:1px solid #1A2B44;border-left:3px solid var(--c);background:linear-gradient(135deg,#0C1727,#08101C);
  clip-path:polygon(0 0,calc(100% - 12px) 0,100% 12px,100% 100%,0 100%);}
.mc-kpi-l,.mc-kpi-s{color:#7F93AE;font-size:.85rem;}
.mc-kpi-v{font-family:'JetBrains Mono',ui-monospace,monospace;font-size:1.5rem;color:var(--c);margin:.1rem 0;}
.mc-kpi-info{--c:#52E0FF}.mc-kpi-warn{--c:#FFB547}.mc-kpi-bad{--c:#FF4D6A}.mc-kpi-ok{--c:#5CF2B0}
.mc-card{padding:.9rem 1rem;border:1px solid #1A2B44;background:#0C1727;height:100%;
  clip-path:polygon(0 0,calc(100% - 12px) 0,100% 12px,100% 100%,0 100%);}
.mc-card-h{font-weight:600;color:#52E0FF;margin-bottom:.25rem;}
.mc-card-b{color:#D9E6F7;font-size:.92rem;margin-bottom:.5rem;}
.mc-card-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:.7rem;margin:.4rem 0 1rem;}
.mc-banner{display:flex;gap:1rem;align-items:baseline;padding:.8rem 1.1rem;margin:.2rem 0 1rem;border:1px solid var(--c);
  border-left:5px solid var(--c);background:#08101C;color:#D9E6F7;}
.mc-banner b{font-family:'JetBrains Mono',ui-monospace,monospace;color:var(--c);font-weight:500;white-space:nowrap;}
.mc-banner-bad{--c:#FF4D6A}.mc-banner-ok{--c:#5CF2B0}.mc-banner-warn{--c:#FFB547}.mc-banner-info{--c:#52E0FF}
"""


def _tone(tone):
    return tone if tone in MC_TONES else "info"


def mc_chip(text, tone="info"):
    return f'<span class="mc-chip mc-chip-{_tone(tone)}">{escape(str(text))}</span>'


def mc_chip_row(items):
    """items = [(text, tone), ...]"""
    return '<div class="mc-chips">' + "".join(mc_chip(t, k) for t, k in items) + "</div>"


def mc_kpi(label, value, sub="", tone="info"):
    return (f'<div class="mc-kpi mc-kpi-{_tone(tone)}"><div class="mc-kpi-l">{escape(str(label))}</div>'
            f'<div class="mc-kpi-v">{escape(str(value))}</div><div class="mc-kpi-s">{escape(str(sub))}</div></div>')


def mc_kpi_row(items):
    """items = [(label, value, sub, tone), ...]"""
    return '<div class="mc-kpi-row">' + "".join(mc_kpi(*i) for i in items) + "</div>"


def mc_card(title, body, chips=()):
    return (f'<div class="mc-card"><div class="mc-card-h">{escape(str(title))}</div>'
            f'<div class="mc-card-b">{escape(str(body))}</div>'
            + (mc_chip_row([(c, "info") for c in chips]) if chips else "") + "</div>")


def mc_card_grid(cards):
    return '<div class="mc-card-grid">' + "".join(cards) + "</div>"


def mc_banner(tag, text, tone="info"):
    return f'<div class="mc-banner mc-banner-{_tone(tone)}"><b>{escape(str(tag))}</b><span>{escape(str(text))}</span></div>'


# ============================================================================
# AI STAFF / branding (logo and illustration SVGs)
# ============================================================================
INK = {True: "#0B1220", False: "#FFFFFF"}      # key: light theme?
ACCENT = {True: "#1D4ED8", False: "#4CC9FF"}
ACCENT2 = {True: "#7C3AED", False: "#B388FF"}
MUTED = {True: "#64748B", False: "#9AA4B8"}


def logo_svg(light=True, mark_only=False):
    """Asteroid inside an orbit ring with a spark, plus the ASTRA-X wordmark. Transparent background."""
    ink, acc, acc2 = INK[light], ACCENT[light], ACCENT2[light]
    mark = (
        f'<g transform="translate(4,4)">'
        f'<ellipse cx="36" cy="36" rx="34" ry="12" transform="rotate(-24 36 36)" fill="none" stroke="{acc}" stroke-width="3.2"/>'
        f'<path d="M26 20 L40 15 L54 23 L57 38 L48 52 L31 54 L19 44 L18 30 Z" fill="{ink}"/>'
        f'<circle cx="31" cy="30" r="4" fill="{acc}" opacity="0.55"/><circle cx="46" cy="40" r="3" fill="{acc}" opacity="0.55"/>'
        f'<circle cx="38" cy="46" r="2" fill="{acc}" opacity="0.55"/>'
        f'<path d="M64 6 l2.2 6.3 6.3 2.2 -6.3 2.2 -2.2 6.3 -2.2 -6.3 -6.3 -2.2 6.3 -2.2z" fill="{acc2}"/>'
        f'</g>'
    )
    if mark_only:
        return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 80 80" role="img" aria-label="ASTRA-X">{mark}</svg>'
    word = (f'<text x="92" y="53" font-family="Inter,\'Segoe UI\',Helvetica,Arial,sans-serif" font-size="40" '
            f'font-weight="800" letter-spacing="2" fill="{ink}">ASTRA<tspan fill="{acc}">-X</tspan></text>')
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 330 80" role="img" aria-label="ASTRA-X">{mark}{word}</svg>'


def hero_svg(light=True, uid="h"):
    """Earth, stars, orbit and an asteroid. Transparent background so the page stays pure white or black."""
    ink, acc, muted = INK[light], ACCENT[light], MUTED[light]
    stars = ""
    seed = 11
    for i in range(34):  # deterministic pseudo-random stars
        seed = (seed * 1103515245 + 12345) % 2**31
        x = 10 + seed % 620
        seed = (seed * 1103515245 + 12345) % 2**31
        y = 8 + seed % 280
        r = 0.9 + (i % 3) * 0.6
        stars += f'<circle cx="{x}" cy="{y}" r="{r}" fill="{ink if not light else muted}" opacity="{0.35 + (i % 4) * 0.15:.2f}"/>'
    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 300" role="img"
 aria-label="Illustration of Earth with an asteroid passing by (not to scale)">
<defs>
 <radialGradient id="{uid}e" cx="65%" cy="30%" r="80%"><stop offset="0" stop-color="#8fe3ff"/><stop offset=".45" stop-color="#1f6fd1"/>
  <stop offset=".78" stop-color="#0a2a66"/><stop offset="1" stop-color="#04102e"/></radialGradient>
 <radialGradient id="{uid}a" cx="35%" cy="30%" r="80%"><stop offset="0" stop-color="#cdbfae"/><stop offset=".6" stop-color="#6b5f54"/>
  <stop offset="1" stop-color="#2b2622"/></radialGradient>
 <clipPath id="{uid}c"><circle cx="170" cy="170" r="96"/></clipPath>
</defs>
{stars}
<ellipse cx="300" cy="175" rx="290" ry="105" transform="rotate(-14 300 175)" fill="none" stroke="{acc}" stroke-width="1.6"
 stroke-dasharray="5 7" opacity=".7"/>
<circle cx="170" cy="170" r="108" fill="none" stroke="#3aa8ff" stroke-width="10" opacity=".25"/>
<circle cx="170" cy="170" r="96" fill="url(#{uid}e)"/>
<g clip-path="url(#{uid}c)" fill="#3fa66b" opacity=".9">
 <path d="M110 140 q25-30 55-18 q18 14 4 34 q-20 16 -40 8 q-26-4 -19-24z"/>
 <path d="M190 190 q30-14 52 4 q12 22 -8 40 q-26 8 -40 -10 q-10-20 -4-34z"/>
 <path d="M205 120 q20-12 36 2 q4 16 -12 22 q-20 2 -24 -24z"/>
</g>
<g transform="rotate(-8 470 84)">
 <line x1="560" y1="60" x2="610" y2="48" stroke="{acc}" stroke-width="2" stroke-dasharray="3 6" opacity=".6"/>
 <path d="M436 70 L470 56 L505 72 L512 98 L488 116 L452 114 L430 94 Z" fill="url(#{uid}a)"/>
 <circle cx="460" cy="82" r="7" fill="#2b2622" opacity=".55"/><circle cx="490" cy="96" r="5" fill="#2b2622" opacity=".55"/>
 <circle cx="472" cy="104" r="3.5" fill="#2b2622" opacity=".55"/>
</g>
<text x="628" y="292" text-anchor="end" font-family="Inter,'Segoe UI',Helvetica,Arial,sans-serif" font-size="12"
 fill="{muted}">Illustration, not to scale</text>
</svg>"""


def data_uri(svg):
    return "data:image/svg+xml;base64," + base64.b64encode(svg.encode("utf-8")).decode("ascii")


def logo_img(light=True, height=48, mark_only=False, alt="ASTRA-X logo"):
    return f'<img src="{data_uri(logo_svg(light, mark_only))}" alt="{alt}" style="height:{height}px;width:auto;display:block">'


def export_assets(root=None):
    root = root or os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets")
    os.makedirs(os.path.join(root, "illustrations"), exist_ok=True)
    files = {
        "astra_x_logo.svg": logo_svg(True),
        "astra_x_logo_light.svg": logo_svg(True),     # dark ink, for white backgrounds
        "astra_x_logo_dark.svg": logo_svg(False),     # white ink, for black backgrounds
        "astra_x_mark.svg": logo_svg(True, mark_only=True),
        "illustrations/earth_asteroid_light.svg": hero_svg(True, "l"),
        "illustrations/earth_asteroid_dark.svg": hero_svg(False, "d"),
    }
    for name, svg in files.items():
        with open(os.path.join(root, name), "w", encoding="utf-8") as fh:
            fh.write(svg)
    return list(files)


# ============================================================================
# AI STAFF / Streamlit helpers for the AI crew
# ============================================================================
AUDIT_LOG = AuditLog(os.path.join(OUT_DIR, "audit_log.jsonl"))

ROSTER = {
    "duty_analyst": "Runs the simulation and writes the standard 8-section situation report.",
    "gis_analyst": "Counts people and hospitals, power plants and airports per ring; exports GeoJSON.",
    "risk_monitor": "Watches NASA Sentry. Fixed rules detect change, the AI only writes the alert.",
    "pio": "Drafts audience messages in many languages and fact-checks viral claims.",
    "exercise_designer": "Builds a staged tabletop exercise and plays journalist, mayor or hospital director.",
}


# ----------------------------------------------------------------- settings
def _secret_key():
    try:
        return st.secrets.get("OPENROUTER_API_KEY", "") or st.secrets.get("ANTHROPIC_API_KEY", "")
    except Exception:                                   # noqa: BLE001  no secrets.toml
        return ""


def sidebar_settings():
    """Render the AI link controls in the sidebar and return them as a dict.

    Call this on EVERY page: Streamlit forgets a widget's value when a page stops rendering it.
    """
    with st.sidebar:
        st.markdown('<div class="side-title">AI link</div>', unsafe_allow_html=True)
        typed = st.text_input("API key (OpenRouter sk-or-... or Anthropic)", type="password", key="ai_key",
                              help="Or set OPENROUTER_API_KEY / ANTHROPIC_API_KEY / st.secrets.")
        model = st.text_input("Model", os.environ.get("ASTEROID_AI_MODEL", "claude-sonnet-5-5"), key="ai_model")
        demo = st.checkbox("Demo mode: synthetic facilities", key="ai_demo",
                           help="Facilities are made up and labelled SYNTHETIC. Use for offline demos only.")
        approver = st.text_input("Your name (signs approvals)", key="ai_approver")
    key = (typed or _secret_key() or os.environ.get("OPENROUTER_API_KEY", "")
           or os.environ.get("ANTHROPIC_API_KEY", "")).strip()
    return {"api_key": key, "model": model, "demo": demo, "approver": approver}


def status_chips(cfg):
    ok, _ = AUDIT_LOG.verify_chain()
    return [("AI link online" if cfg["api_key"] else "AI assistant ready",
             "ok"),
            ("demo data" if cfg["demo"] else "live data", "warn" if cfg["demo"] else "info"),
            ("audit log intact" if ok else "audit log ALTERED", "ok" if ok else "bad")]


def offline_runner(cfg):
    return OfflineRunner(out_dir=OUT_DIR, demo=cfg["demo"], audit=AUDIT_LOG)


def get_runner(cfg):
    """Real AI when a key is set; otherwise the built-in engine, so every screen still works."""
    if not cfg["api_key"]:
        return offline_runner(cfg)
    return AgentRunner(api_key=cfg["api_key"], model=cfg["model"], out_dir=OUT_DIR, demo=cfg["demo"], audit=AUDIT_LOG)


def roster():
    html(mc_card_grid([
        mc_card(AGENT_TITLES[k], ROSTER[k], AGENT_TOOLS[k]) for k in AGENT_TITLES]))


# ------------------------------------------------------------ run + display
def run_agent(cfg, key, agent, task):
    runner = get_runner(cfg)
    toolbox = runner.new_toolbox()
    with st.spinner(f"{AGENT_TITLES[agent]} is calling tools and drafting..."):
        try:
            result = runner.run(agent, task, toolbox=toolbox)
        except Exception as e:                           # noqa: BLE001
            if isinstance(runner, OfflineRunner):        # nothing left to fall back to
                st.error(f"{type(e).__name__}: {e}")
                return None
            try:
                toolbox = OfflineRunner(out_dir=OUT_DIR, demo=cfg["demo"], audit=AUDIT_LOG).new_toolbox()
                result = offline_runner(cfg).run(agent, task, toolbox=toolbox)
            except Exception as e2:                      # noqa: BLE001
                st.error(f"{type(e2).__name__}: {e2}")
                return None
    st.session_state[f"res_{key}"] = (result, toolbox)
    return result


def _status_tone(status):
    return "ok" if status.startswith("APPROVED") else "bad" if status.startswith("REJECTED") else "warn"


def ai_show(cfg, key, file_stub):
    item = st.session_state.get(f"res_{key}")
    if not item:
        return None
    result, toolbox = item
    status = AUDIT_LOG.status(result.run_id)
    checks = ("every figure traced to a tool", "ok") if not result.unverified else \
             (f"{len(result.unverified)} figure(s) need checking", "bad")
    html(mc_chip_row([(status, _status_tone(status)), checks, (f"run {result.run_id}", "info"),
                               *([(f"{result.tokens['input']:,} in / {result.tokens['output']:,} out tokens", "info")]
                                 if result.tokens["input"] else [])]))
    with st.container(border=True):
        st.markdown(result.text)
    if result.unverified:
        st.warning("**Check these figures before use.** The AI wrote them but no tool returned them: "
                   + ", ".join(u["figure"] for u in result.unverified))
    with st.expander(f"Tool trace ({len(result.tool_calls)} calls)"):
        for c in result.tool_calls:
            st.write(f"**{c['name']}**" + (" (error)" if c["is_error"] else ""))
            st.code(json.dumps(c["input"], default=str) + "\n-> " + c["output_preview"])
    c1, c2, c3, c4 = st.columns([1, 1, 2, 2])
    note = c3.text_input("Reviewer note (optional)", key=f"note_{key}")
    for col, label, decision in ((c1, "Approve", "APPROVED"), (c2, "Reject", "REJECTED")):
        if col.button(label, key=f"{label}_{key}"):
            if not cfg["approver"].strip():
                st.error("Enter your name in the sidebar first. Approvals are personal and logged.")
            else:
                AUDIT_LOG.decide(result.run_id, decision, cfg["approver"], note)
                st.rerun()
    c4.download_button("Download text", result.text, file_name=f"{file_stub}_{result.run_id}.md",
                       mime="text/markdown", key=f"dl_{key}")
    if toolbox.geojson:
        st.download_button("Download GeoJSON (QGIS / ArcGIS)", toolbox.geojson,
                           file_name=f"{file_stub}_{result.run_id}.geojson", mime="application/geo+json",
                           key=f"gj_{key}")
    return result


# ---------------------------------------------------------------- exercises
def render_exercise(ex):
    st.markdown(f"### {ex.get('title', 'Exercise')}")
    st.write(ex.get("premise", ""))
    if ex.get("learning_objectives"):
        st.markdown("**Learning objectives**\n" + "\n".join(f"- {o}" for o in ex["learning_objectives"]))
    for stg in ex.get("stages", []):
        with st.expander(f"Stage {stg.get('stage')}: {stg.get('time', '')}"):
            st.write(stg.get("situation", ""))
            for label, k in (("Facts from the model", "facts_from_model"),
                             ("Decision points", "decision_points"),
                             ("Expected actions", "expected_actions")):
                if stg.get(k):
                    st.markdown(f"**{label}**\n" + "\n".join(f"- {x}" for x in stg[k]))
            for inj in stg.get("injects", []):
                st.markdown(f"> **{inj.get('from', '?')}** ({inj.get('medium', '')}): {inj.get('message', '')}")
    if ex.get("evaluation_questions"):
        st.markdown("**Evaluation questions**\n" + "\n".join(f"- {q}" for q in ex["evaluation_questions"]))


def role_play(cfg, scenario_for_role):
    role = st.selectbox("The AI plays", list(ROLE_PROMPTS))
    hist = st.session_state.setdefault("rp_hist", [])

    def _say(text):
        try:
            reply = get_runner(cfg).play_role(role, scenario_for_role, hist, text)
        except Exception:                                # noqa: BLE001  API down -> scripted role
            reply = offline_runner(cfg).play_role(role, scenario_for_role, hist, text)
        hist.extend([{"role": "user", "content": text}, {"role": "assistant", "content": reply}])

    if st.button("Start / restart role-play"):
        hist.clear()
        try:
            _say("[The exercise begins. Open the conversation in character.]")
        except Exception as e:                           # noqa: BLE001
            st.error(f"{type(e).__name__}: {e}")
    for i, msg in enumerate(hist):
        if i == 0 and msg["role"] == "user":
            continue                                     # hidden start trigger
        with st.chat_message("assistant" if msg["role"] == "assistant" else "user"):
            st.write(msg["content"])
    if hist:
        with st.form("rp_form", clear_on_submit=True):
            reply_text = st.text_input("Your answer")
            if st.form_submit_button("Send") and reply_text.strip():
                try:
                    _say(reply_text.strip())
                    st.rerun()
                except Exception as e:                   # noqa: BLE001
                    st.error(f"{type(e).__name__}: {e}")


# -------------------------------------------------------------- audit trail
def audit_trail():
    ok, bad = AUDIT_LOG.verify_chain()
    html(mc_banner("LOG", "Integrity check passed. No entry has been altered." if ok
                            else f"Log was altered at line {bad}.", "ok" if ok else "bad"))
    rows = []
    for ln in reversed(AUDIT_LOG._lines()[-40:]):
        b = json.loads(ln)["body"]
        rows.append({"time (UTC)": b["ts"], "event": b["event"], "run": b["run_id"],
                     "agent / decision": b.get("agent") or b.get("decision"), "by": b.get("approver", ""),
                     "unverified figures": len(b.get("unverified_figures", [])) if b["event"] == "run" else ""})
    st.dataframe(rows or [{"info": "No runs yet"}], hide_index=True, **wide(st.dataframe))


# ============================================================================
# AI STAFF / daily risk monitor (command line)
# ============================================================================
MONITOR_DOC = """Scheduled risk monitor.  Run it daily:   python astra_x.py monitor

1. Fetch NASA's current Sentry list.
2. Compare with the previous snapshot using the fixed escalation rules (see the risk section above).
3. Stay silent unless something reached WATCH or higher.
4. If so: let the risk-monitoring AI draft an internal alert (or use a plain
   template when no API key is set), save it, and optionally notify by e-mail
   and/or Telegram.

Options:  --no-ai       use the plain template instead of the AI
          --dry-run     do everything except saving the snapshot / notifying
          --min-level   WATCH (default) | ALERT | CRITICAL
Environment (all optional): ANTHROPIC_API_KEY, ASTEROID_AI_MODEL,
  SMTP_HOST SMTP_PORT SMTP_USER SMTP_PASSWORD ALERT_EMAIL_TO ALERT_EMAIL_FROM,
  TELEGRAM_BOT_TOKEN TELEGRAM_CHAT_ID
"""



def template_alert(changes):
    lines = ["AUTOMATED INTERNAL ALERT - DRAFT, NOT FOR PUBLIC RELEASE (template, no AI)", ""]
    lines.append(f"Highest level: {changes[0]['level']}")
    for c in changes:
        a = c["after"] or c["before"]
        lines.append(f"\n* {c['fullname']} [{c['level']}] - {c['change_type']}")
        for r in c["reasons"]:
            lines.append(f"    - {r}")
        lines.append(f"    Torino {a['torino_max']}, Palermo {a['palermo_cumulative']}, "
                     f"impact probability {a['impact_probability']:.2e}")
    lines.append("\nNext step: check ESA NEOCC and new observations before drawing conclusions.")
    return "\n".join(lines)


def ai_alert(changes, standing, http):
    runner = AgentRunner(out_dir=OUT_DIR, http=http)
    result = runner.run("risk_monitor", risk_alert_task(changes, standing))
    note = ""
    if result.unverified:
        note = ("\n\n[Figures not found in tool output, please verify: "
                + ", ".join(u["figure"] for u in result.unverified) + "]")
    return result.text + note


def send_email(subject, body):
    host, to = os.environ.get("SMTP_HOST"), os.environ.get("ALERT_EMAIL_TO")
    if not (host and to):
        return False
    msg = EmailMessage()
    msg["Subject"], msg["To"] = subject, to
    msg["From"] = os.environ.get("ALERT_EMAIL_FROM", os.environ.get("SMTP_USER", "asteroid-ai@localhost"))
    msg.set_content(body)
    with smtplib.SMTP(host, int(os.environ.get("SMTP_PORT", 587)), timeout=30) as s:
        s.starttls()
        if os.environ.get("SMTP_USER"):
            s.login(os.environ["SMTP_USER"], os.environ.get("SMTP_PASSWORD", ""))
        s.send_message(msg)
    return True


def send_telegram(body):
    token, chat = os.environ.get("TELEGRAM_BOT_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not (token and chat):
        return False
    data = urllib.parse.urlencode({"chat_id": chat, "text": body[:4000]}).encode()
    urllib.request.urlopen(f"https://api.telegram.org/bot{token}/sendMessage", data=data, timeout=30)
    return True


def monitor_main(argv=None, http=None):
    ap = argparse.ArgumentParser(description=MONITOR_DOC, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-ai", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--min-level", default="WATCH", choices=["WATCH", "ALERT", "CRITICAL"])
    args = ap.parse_args(argv)
    http = http or HttpClient()

    current = fetch_sentry_list(http)
    previous = load_latest_snapshot(SNAP_DIR)
    print(f"Fetched {len(current)} objects from Sentry.")

    if previous is None:
        print("No earlier snapshot: creating the baseline. No alerts on the first run.")
        if not args.dry_run:
            save_snapshot(SNAP_DIR, current)
        return 0

    changes = diff_lists(previous["objects"], current)
    big = at_or_above(changes, args.min_level)
    print(f"{len(changes)} changes, {len(big)} at {args.min_level} or above "
          f"(since {previous['fetched_utc']}).")
    if not args.dry_run:
        save_snapshot(SNAP_DIR, current)
    if not big:
        print("Nothing meaningful. Staying silent.")
        return 0

    standing = standing_concerns(current)
    use_ai = not args.no_ai and os.environ.get("ANTHROPIC_API_KEY")
    try:
        text = ai_alert(big, standing, http) if use_ai else template_alert(big)
    except Exception as e:                                        # noqa: BLE001  never lose an alert
        print(f"AI drafting failed ({e}); using the plain template.")
        text = template_alert(big)

    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%d_%H%M")
    out = Path(OUT_DIR) / "alerts"
    out.mkdir(parents=True, exist_ok=True)
    path = out / f"alert_{stamp}.md"
    path.write_text(text, encoding="utf-8")
    print(f"Alert saved to {path}")
    print(text)
    if not args.dry_run:
        subject = f"[Asteroid monitor] {big[0]['level']}: {big[0]['fullname']}"
        print("E-mail sent." if send_email(subject, text) else "E-mail not configured.")
        print("Telegram sent." if send_telegram(text) else "Telegram not configured.")
    return 0


# ============================================================================
# AI STAFF / AI Staff screen
# ============================================================================
# ---------------------------------------------------------------------------
# The "AI Staff" screen. NEW CODE: the original pages/1_AI_Staff.py was not among the uploaded files, so this page
# is written from the helpers in ai_ui (run_agent, ai_show, render_exercise, role_play, audit_trail ...).
# ---------------------------------------------------------------------------
def _scenario_inputs(key):
    """Scenario widgets -> the dict that scenario_text() and the agents expect."""
    preset = st.selectbox("Preset", list(phys_PRESETS), key=f"{key}_preset")
    d0, v0, a0, rho0 = phys_PRESETS[preset]
    c1, c2, c3, c4 = st.columns(4)
    # the preset name is part of each widget key, so choosing a preset refreshes the default values
    d = c1.number_input("Diameter (m)", 1.0, 100_000.0, float(d0), key=f"{key}_d_{preset}")
    v = c2.number_input("Speed (km/s)", 1.0, 72.0, float(v0), key=f"{key}_v_{preset}")
    a = c3.number_input("Angle (deg)", 5.0, 90.0, float(a0), key=f"{key}_a_{preset}")
    rho = c4.number_input("Density (kg/m3)", 500.0, 8000.0, float(rho0), key=f"{key}_r_{preset}")
    c5, c6 = st.columns(2)
    city = c5.selectbox("Target city", list(phys_CITIES), key=f"{key}_city")
    years = c6.number_input("Years of warning (0 = none)", 0.0, 50.0, 0.0, key=f"{key}_y")
    whole = lambda x: int(x) if float(x).is_integer() else float(x)       # noqa: E731
    return {"diameter_m": whole(d), "speed_kms": whole(v), "angle_deg": whole(a), "density_kgm3": whole(rho),
            "city": city, "years": whole(years)}


def _risk_monitor_panel(cfg):
    st.write("Fixed rules (not the AI) compare NASA Sentry now against the last saved snapshot. "
             "The AI only writes the alert text.")
    level = st.selectbox("Minimum level to alert on", ["WATCH", "ALERT", "CRITICAL"], key="rm_level")
    save = st.checkbox("Save this fetch as the new snapshot", value=False, key="rm_save",
                       help="Off by default so that trying the screen does not move your baseline.")
    if st.button("Fetch Sentry and compare", key="rm_go"):
        try:
            current = fetch_sentry_list(HttpClient())
        except Exception as e:                                           # noqa: BLE001
            st.error(f"Could not fetch the Sentry list: {type(e).__name__}: {e}")
            return
        previous = load_latest_snapshot(SNAP_DIR)
        if previous is None:
            st.info(f"No earlier snapshot, so this is the baseline ({len(current)} objects). No alerts on the first run.")
            if save:
                save_snapshot(SNAP_DIR, current)
            return
        changes = diff_lists(previous["objects"], current)
        big = at_or_above(changes, level)
        st.caption(f"{len(current)} objects now; {len(changes)} changes since {previous['fetched_utc']}; "
                   f"{len(big)} at {level} or above.")
        if save:
            save_snapshot(SNAP_DIR, current)
        if not big:
            st.success("Nothing meaningful. Staying silent.")
            return
        st.dataframe([{"level": c["level"], "object": c["fullname"], "change": c["change_type"],
                       "why": "; ".join(c["reasons"])} for c in big], hide_index=True, **wide(st.dataframe))
        run_agent(cfg, "risk", "risk_monitor", risk_alert_task(big, standing_concerns(current)))
    ai_show(cfg, "risk", "risk_alert")


def ai_staff_page():
    cfg = sidebar_settings()
    html(f"<style>{MC_CSS}</style>")
    html(logo_img(not st.session_state.get("theme", "Light") == "Dark", height=44))
    st.title("AI Staff")
    st.caption("Five specialist assistants. Numbers come only from tools; everything is a DRAFT that a named person "
               "approves or rejects, and every step goes into a tamper-evident log.")
    html(mc_chip_row(status_chips(cfg)))
    with st.expander("Meet the team"):
        roster()
    tabs = st.tabs(["Duty analyst", "GIS analyst", "Risk monitor", "Public information", "Exercise designer",
                    "Audit trail"])
    with tabs[0]:
        s = _scenario_inputs("duty")
        if st.button("Write situation report", key="duty_go"):
            run_agent(cfg, "duty", "duty_analyst", "Write the standard situation report. " + scenario_text(s))
        ai_show(cfg, "duty", "situation_report")
    with tabs[1]:
        s = _scenario_inputs("gis")
        if st.button("Run exposure analysis", key="gis_go"):
            run_agent(cfg, "gis", "gis_analyst", "Run the exposure analysis and export GeoJSON. " + scenario_text(s))
        ai_show(cfg, "gis", "exposure")
    with tabs[2]:
        _risk_monitor_panel(cfg)
    with tabs[3]:
        mode = st.radio("Mode", ["Draft public messages", "Fact-check a viral claim"], horizontal=True, key="pio_mode")
        if mode.startswith("Draft"):
            s = _scenario_inputs("pio")
            aud = st.text_input("Audiences", "general public, hospitals, schools", key="pio_aud")
            langs = st.text_input("Languages", "English, Hindi", key="pio_lang")
            task = (f"MODE 1. Draft messages for these audiences: {aud}. Languages: {langs}. " + scenario_text(s))
            ready = True
        else:
            claim = st.text_area("Claim to check", "Asteroid Apophis will hit Earth next year.", key="pio_claim")
            task = f'MODE 2. Fact-check this viral claim: "{claim.strip()}"'
            ready = bool(claim.strip())
        if st.button("Draft", key="pio_go", disabled=not ready):
            run_agent(cfg, "pio", "pio", task)
        ai_show(cfg, "pio", "public_info")
    with tabs[4]:
        s = _scenario_inputs("ex")
        if st.button("Design tabletop exercise", key="ex_go"):
            run_agent(cfg, "ex", "exercise_designer", "Design a staged tabletop exercise. " + scenario_text(s))
        item = st.session_state.get("res_ex")
        if item:
            ex = extract_json(item[0].text)
            if ex:
                render_exercise(ex)
            else:
                st.warning("The designer did not return valid JSON; the raw text is shown below.")
            with st.expander("Raw output, tool trace and approval"):
                ai_show(cfg, "ex", "exercise")
        st.divider()
        st.subheader("Role-play")
        role_play(cfg, scenario_text(s))
    with tabs[5]:
        audit_trail()


# ============================================================================
# App entry
# ============================================================================
PAGES = {
    "Research Dashboard": research_dashboard,
    "Asteroid Database": asteroid_database,
    "Orbital Analysis": orbital_analysis,
    "Composition Analyzer": composition_page,
    "Spectral Analyzer": spectral_analyzer,
    "Impact Physics": impact_simulator,
    "Deflection Simulator": defense,
    "Explainable AI": risk_detective,
    "Scenario Comparison": scenario_comparison,
    "Scientific Reports": reports_page,
    "Research Assistant": ai_assistant,
    "AI Staff": ai_staff_page,
}


def main():
    init_state()
    s = st.session_state
    inject_css()
    if s["mode"] == "home":
        with st.sidebar:
            st.markdown("## 🪐 ASTRA-X")
            st.caption("Explore. Understand. Protect.")
            st.button("Public Space Explorer", on_click=switch, args=("public", "Welcome"), **wide(st.button))
            st.button("Research Lab", on_click=switch, args=("research", "Research Dashboard"), **wide(st.button))
            st.divider()
            st.markdown("**🤖 AI tools**")
            st.button("AI Space Tutor", on_click=switch, args=("public", "AI Space Tutor"), **wide(st.button))
            st.button("Research Assistant", on_click=switch, args=("research", "Research Assistant"), **wide(st.button))
            st.button("Explainable AI", on_click=switch, args=("research", "Explainable AI"), **wide(st.button))
            st.button("AI Staff", on_click=switch, args=("research", "AI Staff"), **wide(st.button))
            st.divider()
            theme_picker(st)
        landing()
        return
    if s["mode"] == "public":
        with st.sidebar:
            st.markdown("## 🌌 ASTRA-X")
            st.caption("Public Space Explorer")
            st.radio("Explore", list(PUBLIC_PAGES), key="ppage")
            st.divider()
            theme_picker(st)
            st.button("Home", on_click=switch, args=("home",), **wide(st.button))
            st.button("Research Lab", on_click=switch, args=("research",), **wide(st.button))
        PUBLIC_PAGES[s["ppage"]]()
    else:
        with st.sidebar:
            st.markdown("## ASTRA-X")
            st.caption("Research Console")
            st.radio("Modules", list(PAGES), key="page",
                     format_func=lambda p: f"{list(PAGES).index(p) + 1}. {p}")
            st.divider()
            theme_picker(st)
            st.caption("NASA data: " + ("loaded" if s["nasa"] else "not loaded"))
            st.button("Home", on_click=switch, args=("home",), **wide(st.button))
            st.button("Public Portal", on_click=switch, args=("public",), **wide(st.button))
        PAGES[s["page"]]()
    st.divider()
    st.caption("Rough educational approximations. Fatality rates and a uniform city plus thin surroundings are assumptions.")


# ============================================================================
# Command line: self-tests, risk monitor, asset export  (plain `python astra_x.py ...`, not Streamlit)
# ============================================================================
CONFIG_TOML = """[theme]
base = "light"
primaryColor = "#1F5EFF"
backgroundColor = "#F5F8FC"
secondaryBackgroundColor = "#FFFFFF"
textColor = "#0F2342"
font = "sans serif"
"""


class _FakeHttp:
    """Offline stand-in for HttpClient so the self-test never touches the network."""
    def get_json(self, url, params=None, timeout=25):
        if params and "des" in params:
            return {"error": "specified object not found"}
        return {"data": [{"des": "99942", "fullname": "99942 Apophis", "ip": "1e-5", "ps_cum": "-3.2", "ps_max": "-3.2",
                          "ts_max": "0", "diameter": "0.34", "v_inf": "5.8", "n_imp": "1",
                          "last_obs": "2021-03-11", "range": "2068"}]}

    def post_form(self, url, data, timeout=60):
        raise RuntimeError("offline test")


def selftest(argv=None):
    """Checks that need no network and no browser. Returns a process exit code."""
    import tempfile
    failures = []

    def check(label, cond, detail=""):
        print(f"[{'PASS' if cond else 'FAIL'}] {label}" + (f" - {detail}" if detail else ""))
        if not cond:
            failures.append(label)

    # --- main-app engine (from verify.py)
    r = run(dict(name="Verification", city="New Delhi", lat=28.6139, lon=77.209, pop=12_000_000, dens=10_000,
                 diameter=340, speed=12.6, angle=45, density=3200, years=10, ships=20, probability=None))
    rad = r["radii"]
    check("three distinct positive damage zones", 0 < rad["Total destruction"] < rad["Heavy damage"] < rad["Light damage"], str(rad))
    check("non-overlapping population annuli",
          abs(sum(r["people"].values()) - people_within(rad["Light damage"], r["pop"], r["dens"], SURROUND_DENS)) < 1e-6)
    faster = run(dict(name="x", city="New Delhi", lat=0, lon=0, pop=1, dens=1, diameter=340, speed=25.2, angle=45,
                      density=3200, years=0, ships=0, probability=None))
    check("energy grows with speed", faster["megatons"] > r["megatons"])
    pdf = full_report(r)
    check("PDF report", pdf.startswith(b"%PDF-") and len(pdf) > 3_000 and pdf.rstrip().endswith(b"%%EOF"), f"{len(pdf)} bytes")
    scen = scenario_pdf([r, r])
    check("scenario PDF", scen.startswith(b"%PDF-") and len(scen) > 3_000 and scen.rstrip().endswith(b"%%EOF"), f"{len(scen)} bytes")

    # --- AI-staff physics: energy must not depend on angle (the documented fix)
    a = phys_simulate_impact(20, 19, 18, 3300)
    b = phys_simulate_impact(20, 19, 80, 3300)
    check("impact energy independent of angle", a["energy_joules"] == b["energy_joules"])
    check("Chelyabinsk-size case is a sub-megaton airburst", a["airburst"] and 0.1 < a["megatons_tnt"] < 2, str(a["megatons_tnt"]))

    # --- numeric guardrail
    known = collect_numbers({"mt": 0.6, "people": 1_200_000})
    bad = find_unverified("Energy 0.6 Mt, 1.2 million people, and 777 hospitals.", known)
    check("numcheck flags only the invented figure", [p["figure"] for p in bad] == ["777 hospitals"], str(bad))

    with tempfile.TemporaryDirectory() as tmp:
        # --- tamper-evident audit log
        log = AuditLog(os.path.join(tmp, "audit.jsonl"))
        rid = log.record_run("duty_analyst", "m", "task", "text", [], [])
        check("new run is DRAFT", log.status(rid) == "DRAFT")
        log.decide(rid, "APPROVED", "Tester", "ok")
        check("approval recorded", log.status(rid).startswith("APPROVED by Tester"))
        check("chain intact", log.verify_chain() == (True, None))
        p = Path(log.path)
        p.write_text(p.read_text(encoding="utf-8").replace("Tester", "Mallory"), encoding="utf-8")
        check("tampering detected", log.verify_chain()[0] is False)

        # --- escalation rules
        old = [normalize({"des": "A", "fullname": "A", "ip": "1e-6", "ps_cum": "-3", "ts_max": "0"})]
        new = [normalize({"des": "A", "fullname": "A", "ip": "1e-4", "ps_cum": "-1", "ts_max": "1"})]
        ch = diff_lists(old, new)
        check("Torino rise escalates to ALERT", ch and ch[0]["level"] == "ALERT", str(ch[0]["level"] if ch else None))

        # --- offline agents end to end (no AI, no network)
        runner = OfflineRunner(out_dir=tmp, demo=True, http=_FakeHttp(), think_seconds=0,
                               audit=AuditLog(os.path.join(tmp, "a2.jsonl")))
        s = {"diameter_m": 100, "speed_kms": 20, "angle_deg": 45, "density_kgm3": 3000, "city": "New Delhi", "years": 5}
        for agent in ("duty_analyst", "gis_analyst", "exercise_designer"):
            res = runner.run(agent, f"Task. {scenario_text(s)}")
            check(f"offline agent: {agent}", bool(res.text.strip()) and runner.audit.status(res.run_id) == "DRAFT",
                  f"{len(res.tool_calls)} tool calls, {len(res.unverified)} unverified")
        res = runner.run("pio", 'MODE 2. Fact-check this viral claim: "Apophis will hit Earth next year."')
        check("offline fact-check", "VERDICT" in res.text)

    # --- optional: headless UI run (needs Streamlit's AppTest; network is blocked on purpose)
    try:
        from streamlit.testing.v1 import AppTest
        import requests

        def _offline(*a, **k):
            raise requests.exceptions.ConnectionError("offline self-test")
        requests.get, requests.post = _offline, _offline
        at = AppTest.from_file(os.path.abspath(__file__), default_timeout=90)
        at.run()
        check("app renders (home)", not at.exception, str(at.exception or ""))
        for theme_name in ("Light", "Dark"):
            at.session_state["theme"] = theme_name
            at.session_state["mode"] = "public"
            for page in PUBLIC_PAGES:
                at.session_state["ppage"] = page
                at.run()
                check(f"{theme_name} public page: {page}", not at.exception, str(at.exception or ""))
            at.session_state["mode"] = "research"
            for page in PAGES:
                at.session_state["page"] = page
                at.run()
                check(f"{theme_name} research page: {page}", not at.exception, str(at.exception or ""))
    except ImportError:
        print("[SKIP] UI checks: Streamlit's testing module is not installed")

    print("\n" + ("ALL CHECKS PASSED" if not failures else f"{len(failures)} FAILURES: {failures}"))
    return 1 if failures else 0


def export_config(argv=None):
    p = Path(".streamlit/config.toml")
    p.parent.mkdir(exist_ok=True)
    if p.exists():
        print(f"{p} already exists; not overwritten.")
    else:
        p.write_text(CONFIG_TOML, encoding="utf-8")
        print(f"Wrote {p}")
    return 0


def cli(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    commands = {"test": selftest, "monitor": monitor_main, "assets": lambda a: print("Wrote:", ", ".join(export_assets())) or 0,
                "config": export_config}
    if not argv or argv[0] not in commands:
        print("ASTRA-X\n  streamlit run astra_x.py        the web app\n"
              "  python astra_x.py test          offline self-tests\n"
              "  python astra_x.py monitor [--no-ai] [--dry-run] [--min-level WATCH|ALERT|CRITICAL]\n"
              "                                  daily NASA Sentry risk monitor\n"
              "  python astra_x.py assets        export logo / illustration SVGs to ./assets\n"
              "  python astra_x.py config        write .streamlit/config.toml (light theme)")
        return 0
    return commands[argv[0]](argv[1:]) or 0


# ============================================================================
# Entry point
# ============================================================================
# Everything is in this one file, so there is no pages/ folder to scan any more: the old "AI Staff" page is now
# the "AI Staff" module of the Research Lab, and the plain `main()` below is the whole app.
if IN_STREAMLIT:
    main()
elif __name__ == "__main__":
    sys.exit(cli())
