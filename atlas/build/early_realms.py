"""Add early realms that Cliopatria leaves out beyond the Near East, drawn from dated seats of power.

The source starts China with the Shang, India with the sixteen great realms of 600 B.C., Mesoamerica with
the Olmec of La Venta, and the Maya in 247 B.C., and has nothing in Ethiopia, Korea, or southern Spain before
Rome. This script adds the early states the record and the excavations show there: the walled cities of
Liangzhu, Taosi, and Shimao, the Xia, Shu and Ba in Sichuan, the Vedic realms of the Ganges before 600 B.C.,
San Lorenzo and La Venta, the Preclassic Maya of the Mirador Basin, D'mt, Tartessos, and Gojoseon.

Each realm is drawn the way bronze_fix.py draws the Near East: every seat claims land within its reach,
rival seats split the ground along their midlines, and the result is clipped to the coast. Nothing in the
source is replaced. Land the source already gives to a realm in the same years is cut out of the new shapes.

Usage: python3 early_realms.py <in.geojson> <land.geojson> <out.geojson>
"""
import json, sys, math
from shapely.geometry import shape, mapping, Point, Polygon, MultiPoint, box
from shapely.ops import unary_union, voronoi_diagram
from shapely.validation import make_valid
from shapely.strtree import STRtree
from shapely import affinity

SRC, LAND, OUT = sys.argv[1:4]

# ---------------------------------------------------------------- regions, places [lon, lat], and realms
# Each region: bbox [w, s, e, n], places, and realms as (name, places, from, to, reach in km).
REGIONS = {
 'China': ([95, 18, 135, 48], {
   'Liangzhu': (119.99, 30.39), 'Fuquanshan': (121.20, 31.15), 'Sidun': (119.92, 31.73), 'Haochuan': (120.62, 30.75),
   'Taosi': (111.50, 35.88), 'Shimao': (110.29, 38.50), 'Zhaimaoliang': (109.55, 38.95),
   'Erlitou': (112.69, 34.70), 'Wangchenggang': (113.13, 34.40), 'Xinzhai': (113.55, 34.55), 'Dongxiafeng': (111.55, 35.10),
   'Sanxingdui': (104.21, 31.00), 'Jinsha': (104.01, 30.68), 'Chengdu': (104.07, 30.66), 'Shifang': (104.17, 31.13), 'Ya\'an': (103.00, 29.98),
   'Jiangzhou': (106.55, 29.56), 'Fuling': (107.39, 29.70), 'Langzhong': (105.97, 31.58), 'Zhicheng': (108.40, 30.81)},
  [('Liangzhu', ['Liangzhu'], -3300, -2301, 95), ('Liangzhu', ['Fuquanshan', 'Sidun', 'Haochuan'], -3200, -2401, 55),
   ('Taosi', ['Taosi'], -2300, -1901, 85),
   ('Shimao', ['Shimao', 'Zhaimaoliang'], -2300, -1801, 80),
   ('Xia Dynasty', ['Wangchenggang', 'Xinzhai'], -2070, -1601, 85), ('Xia Dynasty', ['Erlitou', 'Dongxiafeng'], -1900, -1601, 95),
   ('Shu', ['Sanxingdui', 'Shifang'], -1700, -1151, 110), ('Shu', ['Jinsha', 'Shifang'], -1150, -651, 110),
   ('Shu', ['Chengdu', 'Shifang', "Ya'an"], -650, -317, 120),
   ('Ba', ['Jiangzhou', 'Fuling', 'Langzhong', 'Zhicheng'], -1046, -317, 110)]),
 'India': ([65, 18, 92, 36], {
   'Hastinapura': (78.00, 29.17), 'Kurukshetra': (76.85, 29.97), 'Indraprastha': (77.24, 28.60), 'Asandivat': (76.65, 29.42),
   'Ahichchhatra': (79.13, 28.37), 'Kampilya': (79.27, 27.62), 'Janakpur': (85.92, 26.73), 'Mithila': (86.10, 26.15), 'Vaishali': (85.13, 25.99),
   'Kashi': (83.00, 25.32), 'Ayodhya': (82.20, 26.80), 'Shravasti': (82.05, 27.51)},
  [('Janapada of Kuru', ['Asandivat', 'Kurukshetra', 'Hastinapura', 'Indraprastha'], -1100, -601, 70),
   ('Janapada of Pañcāla', ['Ahichchhatra', 'Kampilya'], -900, -601, 75),
   ('Janapada of Videha', ['Janakpur', 'Mithila', 'Vaishali'], -900, -601, 65),
   ('Janapada of Kāśī', ['Kashi'], -800, -601, 65),
   ('Janapada of Kosala', ['Ayodhya', 'Shravasti'], -800, -601, 70)]),
 'Mesoamerica': ([-100, 13, -86, 22], {
   'San Lorenzo': (-94.76, 17.75), 'Laguna de los Cerros': (-95.17, 17.83), 'La Venta': (-94.04, 18.10), 'Tres Zapotes': (-95.43, 18.47),
   'Nakbe': (-89.85, 17.68), 'El Mirador': (-89.92, 17.75), 'Tintal': (-90.03, 17.62), 'Wakna': (-89.79, 17.58)},
  [('Olmec Civilization', ['San Lorenzo', 'Laguna de los Cerros'], -1400, -901, 85),
   ('Olmec Civilization', ['La Venta', 'Tres Zapotes'], -900, -651, 85),
   ('El Mirador', ['Nakbe', 'Wakna'], -800, -248, 45), ('El Mirador', ['El Mirador', 'Tintal'], -600, -248, 50)]),
 'Horn of Africa': ([34, 10, 44, 18], {'Yeha': (39.02, 14.29), 'Matara': (39.45, 14.67), 'Hawulti': (39.45, 13.48), 'Kaskase': (39.20, 14.70)},
  [("D'mt", ['Yeha', 'Matara', 'Hawulti', 'Kaskase'], -800, -401, 75)]),
 'Iberia': ([-10, 35, 0, 40], {'Huelva': (-6.95, 37.26), 'El Carambolo': (-6.04, 37.40), 'Carmona': (-5.64, 37.47), 'Niebla': (-6.67, 37.36), 'Cancho Roano': (-5.65, 38.68)},
  [('Tartessos', ['Huelva', 'Niebla', 'El Carambolo', 'Carmona'], -800, -541, 55), ('Tartessos', ['Cancho Roano'], -650, -541, 45)]),
 'Korea': ([118, 33, 131, 44], {'Liaoyang': (123.17, 41.27), 'Haicheng': (122.75, 40.85), 'Pyongyang': (125.75, 39.03), 'Anju': (125.66, 39.62), 'Haeju': (125.72, 38.04)},
  [('Gojoseon', ['Liaoyang', 'Haicheng'], -700, -283, 110), ('Gojoseon', ['Pyongyang', 'Anju', 'Haeju'], -700, -198, 110)]),
 # Rome under the kings, by Livy's account: the city and its first conquests, Alba Longa (about 660 B.C.), Ostia (about
 # 620 B.C.), the Latin towns of Tarquinius Priscus, and Gabii, Signia, and Circeii under Tarquin the Proud.
 'Latium': ([11.8, 41.1, 13.4, 42.3], {
   'Rome': (12.48, 41.89), 'Alba Longa': (12.65, 41.75), 'Ostia': (12.29, 41.75), 'Collatia': (12.68, 41.92), 'Nomentum': (12.65, 42.05),
   'Crustumerium': (12.55, 42.02), 'Gabii': (12.72, 41.89), 'Signia': (12.96, 41.70), 'Circeii': (13.09, 41.24)},
  [('Roman Kingdom', ['Rome'], -753, -509, 16), ('Roman Kingdom', ['Crustumerium'], -750, -509, 8), ('Roman Kingdom', ['Alba Longa'], -660, -509, 15),
   ('Roman Kingdom', ['Ostia'], -620, -509, 10), ('Roman Kingdom', ['Collatia', 'Nomentum'], -600, -509, 9),
   ('Roman Kingdom', ['Gabii', 'Signia', 'Circeii'], -525, -509, 8)]),
}
# In these regions the new shapes replace the source's own rows of the same names, and other realms give way to them
REPLACE = {'Latium': ['Roman Kingdom']}
LINK = {'Roman Kingdom': 40, 'Liangzhu': 160, 'Xia Dynasty': 260, 'Shu': 220, 'Ba': 260, 'Janapada of Kuru': 200, 'Janapada of Pañcāla': 200,
        'Janapada of Videha': 160, 'Janapada of Kosala': 180, 'Olmec Civilization': 160, 'El Mirador': 60, "D'mt": 160, 'Tartessos': 160, 'Gojoseon': 360}

# ---------------------------------------------------------------- geometry helpers (as in bronze_fix.py)
def clean(g):
    if g is None or g.is_empty: return None
    g = make_valid(g)
    if g.geom_type == 'GeometryCollection':
        g = unary_union([p for p in g.geoms if p.geom_type in ('Polygon', 'MultiPolygon')])
    return None if g.is_empty else g

def wobble(x, y):
    dx = 0.035 * (math.sin(1.9 * x + 0.7 * y + 0.3) + 0.6 * math.sin(4.1 * x - 2.3 * y + 1.7) + 0.3 * math.sin(7.7 * y + 2.9 * x))
    dy = 0.035 * (math.sin(1.3 * x - 1.7 * y + 2.1) + 0.6 * math.sin(3.7 * y + 2.9 * x + 0.4) + 0.3 * math.sin(8.3 * x - 1.1 * y))
    return x + dx, y + dy

def warp(poly):
    if poly.geom_type == 'MultiPolygon': return unary_union([warp(p) for p in poly.geoms])
    poly = poly.segmentize(0.03)
    return Polygon([wobble(*c) for c in poly.exterior.coords], [[wobble(*c) for c in r.coords] for r in poly.interiors])

def disk(lon, lat, km):
    d = Point(lon, lat).buffer(km / 111.0, 48)
    return affinity.scale(d, xfact=1 / math.cos(math.radians(lat)), yfact=1, origin=(lon, lat))

def km_between(P, p, q):
    (x1, y1), (x2, y2) = P[p], P[q]
    return 111.0 * math.hypot((x2 - x1) * math.cos(math.radians((y1 + y2) / 2)), y2 - y1)

def links(P, seeds, limit):
    edges = sorted((km_between(P, seeds[i][0], seeds[j][0]), i, j) for i in range(len(seeds)) for j in range(i + 1, len(seeds)))
    parent = list(range(len(seeds)))
    def find(i):
        while parent[i] != i: parent[i] = parent[parent[i]]; i = parent[i]
        return i
    out = []
    for d, i, j in edges:
        if d > limit: break
        a, b = find(i), find(j)
        if a != b: parent[a] = b; out.append((i, j))
    return out

land_all = clean(unary_union([clean(shape(f['geometry'])) for f in json.load(open(LAND))['features'] if f.get('geometry')]))
data = json.load(open(SRC))
for region, names in REPLACE.items():
    bb = box(*REGIONS[region][0]); lo = min(f for _, _, f, _, _ in REGIONS[region][2]); hi = max(t for _, _, _, t, _ in REGIONS[region][2])
    before = len(data['features'])
    data['features'] = [f for f in data['features'] if not (f['properties']['Name'] in names and f.get('geometry') and f['properties']['FromYear'] <= hi
                        and f['properties']['ToYear'] >= lo and shape(f['geometry']).intersects(bb))]
    print(f'  {region}: {before - len(data["features"])} source rows replaced')
src = [(f['properties'], clean(shape(f['geometry']))) for f in data['features'] if f.get('geometry') and f['properties'].get('Kind') == 'p']
src = [(p, g) for p, g in src if g is not None]
tree = STRtree([g for p, g in src])

rows = []
for region, (bb, P, realms) in REGIONS.items():
    env = box(*bb)
    land = clean(land_all.intersection(env.buffer(2)))
    seeds = [(name, pl, f, t, km) for name, pls, f, t, km in realms for pl in pls]
    lo, hi = min(s[2] for s in seeds), max(s[3] for s in seeds)
    # source realms in this region and these years, whose land the new shapes must leave alone
    near = [i for i in tree.query(env) if src[i][0]['FromYear'] <= hi and src[i][0]['ToYear'] >= lo and src[i][1].intersects(env)]
    bounds = {lo, hi + 1}
    for _, _, f, t, _ in seeds: bounds |= {f, t + 1}
    for i in near: bounds |= {max(lo, src[i][0]['FromYear']), min(hi + 1, src[i][0]['ToYear'] + 1)}
    bounds = sorted(b for b in bounds if lo <= b <= hi + 1)
    first = region in REPLACE   # the new realm takes precedence: other realms are cut around it below
    for a, b in zip(bounds, bounds[1:]):
        act = [(name, pl, km) for name, pl, f, t, km in seeds if f <= a <= t]
        if not act: continue
        pts = [Point(*P[pl]) for _, pl, _ in act]
        cells = voronoi_diagram(MultiPoint(pts), envelope=env.buffer(10))
        taken = [src[i][1] for i in near if src[i][0]['FromYear'] <= a <= src[i][0]['ToYear']]
        taken = clean(unary_union(taken)) if taken else None
        by = {}
        for c in cells.geoms:
            k = next(i for i, p in enumerate(pts) if c.contains(p))
            name, pl, km = act[k]
            cw = warp(c)
            d = by.setdefault(name, {'cells': [], 'pieces': []})
            d['cells'].append(cw); d['pieces'].append(cw.intersection(warp(disk(*P[pl], km))).intersection(land))
        for name, d in by.items():
            mine = [(pl, km) for n2, pl, km in act if n2 == name]
            caps = [warp(unary_union([disk(*P[mine[i][0]], 0.6 * mine[i][1]), disk(*P[mine[j][0]], 0.6 * mine[j][1])]).convex_hull)
                    for i, j in links(P, mine, LINK.get(name, 200))]
            if caps: d['pieces'].append(unary_union(caps).intersection(unary_union(d['cells'])).intersection(land))
            g = clean(unary_union(d['pieces']))
            if g is None: continue
            g = clean(g.buffer(0.1, join_style=1).buffer(-0.1, join_style=1).intersection(unary_union(d['cells'])).intersection(land))
            if g is not None and taken is not None and not first: g = clean(g.difference(taken))
            if g is None: continue
            rows.append({'type': 'Feature', 'properties': {'Name': name, 'FromYear': a, 'ToYear': b - 1, 'Kind': 'p', 'MemberOf': ''}, 'geometry': mapping(g), 'region': region})

# merge identical consecutive rows
rows.sort(key=lambda f: (f['properties']['Name'], f['properties']['FromYear']))
merged = []
for f in rows:
    m = merged[-1] if merged else None
    if m and m['properties']['Name'] == f['properties']['Name'] and m['properties']['ToYear'] + 1 == f['properties']['FromYear'] \
       and shape(m['geometry']).symmetric_difference(shape(f['geometry'])).area < 0.004:
        m['properties']['ToYear'] = f['properties']['ToYear']
    else:
        merged.append(f)
# where the new realm takes precedence, cut the other realms of the same years around it
for region in REPLACE:
    mine = [(f['properties']['FromYear'], f['properties']['ToYear'], shape(f['geometry'])) for f in merged if f.get('region') == region]
    if not mine: continue
    lo, hi = min(m[0] for m in mine), max(m[1] for m in mine)
    env = box(*REGIONS[region][0]); out = []; cut = 0
    for f in data['features']:
        p = f['properties']
        if p.get('Kind') != 'p' or not f.get('geometry') or p['ToYear'] < lo or p['FromYear'] > hi or not shape(f['geometry']).intersects(env):
            out.append(f); continue
        g0 = clean(shape(f['geometry']))
        cuts = sorted({p['FromYear'], p['ToYear'] + 1} | {y for a, b, _ in mine for y in (a, b + 1) if p['FromYear'] < y <= p['ToYear']})
        for a, b in zip(cuts, cuts[1:]):
            act = [g for f1, t1, g in mine if f1 <= a <= t1]
            g = clean(g0.difference(unary_union(act))) if act else g0
            if g is None: continue
            q = dict(p); q['FromYear'] = a; q['ToYear'] = b - 1
            out.append({'type': 'Feature', 'properties': q, 'geometry': mapping(g)})
        cut += 1
    data['features'] = out
    print(f'  {region}: {cut} source rows cut around the new shapes')
for f in merged: f.pop('region', None)
data['features'] += merged
json.dump(data, open(OUT, 'w'))
print(f'early realms added: {len(merged)} rows for {len({f["properties"]["Name"] for f in merged})} realms')
