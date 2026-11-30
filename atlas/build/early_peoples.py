"""Curated peoples of the early ages (3500 to 500 B.C.), drawn into the peoples-without-a-state layer.

The historical-basemaps snapshots this layer comes from are thin before the Iron Age: at 3000 B.C. they show
thirteen peoples for the whole world, with Europe, China, Central Asia, Iran, North Africa, and North America
left empty, and some of what they show is out of its time (the Bantu across half of Africa in 3000 B.C.,
Austronesians in Borneo before they left Taiwan, the Urnfield culture in 1500 B.C., La Tene in 700 B.C.).

This script adds snapshots every 250 years from 3500 to 1000 B.C. (and at 850 and 600 B.C.), and in every
snapshot to 500 B.C. draws the archaeological cultures and peoples of the record from dated lists of their
sites and homelands, the way bronze_fix.py draws the realms: each seed claims land within its reach, rival
peoples split the ground along their midlines, and everything is clipped to the coast (and to the Nile valley
for the peoples of the Nile). Source shapes that are out of their time are dropped; the rest give way to the
curated peoples where the two overlap. Dates are rounded to the archaeological phases.

Usage: python3 early_peoples.py <ppl dir> <land.geojson> <rivers.geojson>
Rewrites ppl/praw_<year>.geojson for the early snapshots, adds the new ones to ppl/praw_index.json,
and lists the small island peoples that peoples_erase.py should keep in ppl/small_ok.json.
"""
import json, sys, math, os
from shapely.geometry import shape, mapping, Point, Polygon, MultiPoint, box
from shapely.ops import unary_union, voronoi_diagram
from shapely.validation import make_valid
from shapely.strtree import STRtree
from shapely import affinity

PDIR, LAND, RIVERS = sys.argv[1:4]
SNAPS = [-3500, -3250, -3000, -2750, -2500, -2250, -2000, -1750, -1500, -1250, -1000, -850, -700, -600, -500]

# ---------------------------------------------------------------- peoples
# (name, from, to, seeds, options). A seed is (lon, lat, reach km) or (lon, lat, reach km, from, to).
# options: nile=True keeps the people to the Nile valley; small=True keeps islands under 2,500 sq. km.
PEOPLES = []
def N(name, f, t, seeds, **o): PEOPLES.append((name, f, t, seeds, o))

# ---- Europe: the steppe and the forest
N('Sredny Stog culture', -4500, -3301, [(35.0, 48.0, 230), (32.0, 47.0, 180)])
N('Repin culture', -3700, -3301, [(40.5, 49.5, 250), (45.5, 48.5, 250), (50.0, 51.5, 220)])
N('Yamnaya culture', -3300, -2601, [(35.5, 47.6, 260), (40.5, 47.8, 260), (45.5, 47.5, 260), (49.5, 51.2, 250), (54.5, 52.5, 200),
                                     (32.5, 46.8, 200), (28.7, 45.0, 150, -3100, -2601), (26.0, 43.8, 120, -3000, -2601)])
N('Catacomb culture', -2800, -2201, [(36.5, 47.5, 230), (40.0, 47.5, 230), (43.5, 45.5, 200), (33.5, 46.8, 170)])
N('Poltavka culture', -2700, -2101, [(47.5, 50.0, 220), (51.5, 52.0, 200), (45.5, 47.0, 180)])
N('Multi-cordoned Ware culture', -2200, -1801, [(36.0, 47.5, 250), (32.0, 47.0, 200), (39.5, 47.0, 200)])
N('Abashevo culture', -2200, -1801, [(47.0, 54.5, 200), (40.0, 52.5, 180), (52.0, 54.0, 170)])
N('Sintashta culture', -2100, -1801, [(60.0, 52.6, 170), (58.5, 53.5, 140)])
N('Srubnaya culture', -1900, -1201, [(37.0, 48.0, 250), (42.0, 49.0, 250), (48.0, 51.0, 250), (53.0, 52.5, 200), (45.0, 46.5, 200)])
N('Sabatinovka culture', -1600, -1201, [(31.0, 47.0, 170), (33.5, 45.3, 80)])
N('Belozerka culture', -1200, -1001, [(32.0, 46.8, 170), (35.5, 47.0, 170), (33.8, 45.2, 80)])
N('Cimmerians', -1000, -651, [(35.0, 46.5, 230), (39.5, 46.5, 200), (33.8, 45.2, 90), (31.0, 46.8, 170)])
N('Sauromatians', -700, -501, [(46.0, 48.0, 250), (50.0, 50.0, 220), (43.5, 46.5, 160)])
N('Maykop culture', -3700, -3001, [(40.1, 44.6, 110), (42.5, 44.2, 110), (44.5, 43.6, 90), (38.8, 45.0, 80)])
N('Koban culture', -1100, -501, [(44.0, 43.3, 150), (42.0, 43.8, 110)])
N('Pit-Comb Ware culture', -4200, -2001, [(25.0, 61.5, 220), (31.5, 61.0, 220), (38.5, 57.5, 220), (27.0, 57.5, 170), (44.0, 57.5, 200),
                                          (22.5, 65.0, 220), (34.0, 64.5, 220)])
N('Northern hunter-gatherers', -3500, -1501, [(15.0, 67.0, 250), (20.0, 69.0, 200), (10.0, 62.5, 200), (13.5, 64.5, 200)])
N('Fatyanovo-Balanovo culture', -2800, -1901, [(39.0, 57.0, 200), (45.0, 55.5, 180), (35.5, 56.5, 150)])
N('Cucuteni-Trypillia culture', -5500, -2751, [(30.6, 48.8, 140), (28.3, 48.3, 140), (26.8, 47.4, 130), (27.8, 46.9, 120), (25.9, 48.6, 110)])
N('Usatove culture', -3500, -3001, [(30.6, 46.5, 120), (29.2, 46.9, 100)])
N('Noua culture', -1500, -1101, [(26.5, 47.0, 170), (24.8, 46.8, 120), (28.5, 47.8, 120)])
N('Chernoles culture', -1025, -701, [(30.5, 49.3, 170), (27.0, 49.5, 140)])
N('Trzciniec culture', -1700, -1201, [(21.5, 51.5, 180), (25.0, 51.0, 170)])

# ---- Europe: the north and the centre
N('Funnelbeaker culture', -4000, -2801, [(9.3, 55.9, 170), (11.8, 55.4, 120), (13.6, 55.9, 110), (9.5, 53.3, 170), (6.6, 52.8, 90),
                                         (12.5, 53.6, 140), (16.0, 52.8, 160), (18.6, 52.6, 140), (11.7, 51.9, 120)])
N('Pitted Ware culture', -3200, -2301, [(17.5, 59.5, 170), (18.5, 57.5, 60), (16.5, 61.5, 150)])
N('Globular Amphora culture', -3400, -2801, [(20.5, 51.8, 170), (23.5, 52.2, 150), (25.5, 50.6, 150), (21.5, 53.8, 110)])
N('Baden culture', -3600, -2801, [(19.2, 47.4, 150), (17.0, 48.2, 120), (21.3, 48.6, 110), (19.8, 45.5, 130), (15.5, 49.5, 110)])
N('Corded Ware culture', -2900, -2351, [(11.8, 51.3, 170), (14.5, 50.2, 150), (17.5, 50.0, 150), (20.0, 50.0, 140), (19.0, 52.5, 140),
                                        (22.5, 54.0, 150), (25.5, 55.5, 170), (24.5, 58.5, 150), (27.0, 51.0, 160), (31.0, 52.5, 150),
                                        (9.5, 52.0, 150), (8.5, 47.5, 90), (9.5, 55.8, 140), (14.0, 56.8, 140), (16.0, 59.0, 120)])
N('Únětice culture', -2300, -1601, [(14.5, 50.2, 160), (12.0, 51.4, 150), (16.8, 51.0, 150), (16.6, 49.2, 120), (20.5, 50.3, 140)])
N('Tumulus culture', -1600, -1301, [(11.5, 48.5, 170), (14.5, 49.8, 150), (9.0, 50.5, 150), (8.0, 48.3, 150), (18.0, 47.0, 140), (16.8, 51.0, 150)])
N('Nordic Late Neolithic', -2350, -1701, [(9.5, 56.0, 170), (13.5, 56.3, 160), (15.5, 58.5, 170), (10.0, 59.5, 170), (9.5, 53.5, 150), (12.5, 54.5, 90)])
N('Mierzanowice culture', -2300, -1601, [(21.0, 50.5, 150)])
N('Iwno culture', -2300, -1601, [(18.0, 53.0, 150)])
N('Baltic forest peoples', -3500, -1001, [(25.0, 54.5, 220), (28.5, 53.5, 200), (22.5, 55.5, 150)])
N('Sosnytsia culture', -2000, -1501, [(31.0, 51.5, 180)])
N('North Caucasian culture', -2500, -1701, [(43.5, 43.5, 150), (41.0, 44.3, 120)])
N('Nordic Bronze Age', -1700, -501, [(9.5, 56.0, 170), (13.5, 56.3, 160), (15.5, 58.5, 170), (10.0, 59.5, 170), (10.5, 53.8, 150), (12.5, 54.5, 90)])
N('Lusatian culture', -1300, -501, [(17.0, 51.5, 190), (15.5, 51.2, 150), (19.5, 50.5, 150), (18.0, 53.3, 140), (14.0, 51.8, 120)])
N('Hallstatt culture', -800, -451, [(13.6, 47.6, 160), (11.5, 48.3, 150), (9.0, 48.5, 140), (14.5, 49.8, 140), (5.8, 47.5, 140),
                                    (8.0, 47.2, 110), (16.5, 47.5, 120), (15.0, 46.2, 100)])
N('Jastorf culture', -600, -1, [(10.0, 53.5, 170), (9.3, 55.3, 120)])

# ---- Europe: the Atlantic and the west
N('Passage tomb builders', -3700, -2901, [(-7.0, 53.3, 180), (-8.5, 54.3, 120), (-6.4, 53.7, 90)])
N('Neolithic farmers of Britain', -4000, -3201, [(-1.8, 52.0, 250), (-3.5, 56.5, 200), (-3.3, 59.0, 70)])
N('Grooved Ware culture', -3200, -2451, [(-3.2, 59.0, 80), (-1.8, 51.2, 150), (-1.5, 53.8, 150), (-3.5, 56.5, 150), (-0.5, 52.5, 150),
                                         (-3.8, 52.5, 120), (-7.0, 53.3, 170, -2900, -2451), (-8.5, 54.3, 110, -2900, -2451)])
N('Bell Beaker culture', -2800, -1801, [(-8.8, 38.7, 140), (-3.7, 40.4, 180), (-1.5, 42.5, 140), (-5.5, 41.8, 150), (1.0, 47.0, 180),
                                        (4.8, 45.7, 140), (-2.5, 47.8, 120), (5.5, 52.3, 100), (16.6, 49.2, 110), (19.0, 47.5, 90),
                                        (11.5, 48.3, 110), (10.5, 45.4, 100), (2.5, 42.0, 120), (2.5, 49.3, 150),
                                        (-1.8, 51.2, 150, -2450, -1801), (-3.0, 53.5, 150, -2450, -1801), (-3.0, 56.8, 150, -2450, -1801),
                                        (-7.8, 53.3, 170, -2450, -1801), (-0.5, 52.5, 140, -2450, -1801)])
N('Wessex culture', -2000, -1401, [(-1.8, 51.2, 90)])
N('Ancient Britons', -1800, -1, [(-1.8, 52.0, 250), (-3.5, 56.5, 200), (-3.3, 59.0, 70), (-3.8, 52.5, 150), (-1.0, 54.0, 150)])
N('Ancient Irish', -1800, -1, [(-7.8, 53.3, 180), (-8.5, 54.3, 120), (-6.4, 53.7, 90)])
N('Seine-Oise-Marne culture', -3100, -2401, [(2.5, 49.0, 170), (4.0, 49.3, 120), (0.8, 48.5, 120)])
N('Carnac megalith builders', -4500, -3001, [(-3.1, 47.6, 130), (-2.0, 48.2, 110)])
N('Ferrières culture', -3200, -2801, [(3.9, 43.9, 140), (2.5, 43.5, 110)])
N('Fontbouisse culture', -2800, -2201, [(4.0, 43.8, 140), (2.5, 43.5, 110)])
N('Artenac culture', -2500, -2001, [(0.3, 45.7, 160), (1.5, 46.8, 130)])
N('Rhône culture', -2200, -1601, [(5.0, 45.5, 160), (6.2, 47.0, 130)])
N('Armorican Tumulus culture', -2000, -1301, [(-3.0, 48.0, 140), (-1.5, 47.3, 130), (0.0, 46.5, 130)])
N('Atlantic Bronze Age', -1300, -701, [(-8.0, 42.5, 160), (-8.3, 40.0, 150), (-1.5, 47.5, 170), (-0.5, 45.5, 150), (-3.0, 48.0, 130)])
N('Celts', -700, -1, [(-1.5, 47.5, 180), (0.5, 45.5, 170), (2.5, 47.5, 170), (3.0, 44.5, 150), (-3.0, 48.0, 130), (1.5, 49.5, 160), (4.0, 50.0, 140)])
N('Iberian megalith builders', -4500, -2801, [(-8.0, 38.6, 180), (-8.0, 42.8, 150), (-5.5, 37.4, 160), (1.8, 41.8, 120), (-3.5, 40.5, 200), (-2.0, 37.5, 120)])
N('Los Millares culture', -3200, -2301, [(-2.5, 37.1, 140), (-1.3, 37.8, 110)])
N('Vila Nova culture', -3000, -2201, [(-9.1, 39.2, 120), (-8.2, 38.3, 110)])
N('El Argar culture', -2200, -1551, [(-1.9, 37.3, 130), (-3.6, 37.2, 110), (-1.0, 38.2, 90)])
N('Motillas culture', -2200, -1501, [(-3.3, 39.0, 130)])
N('Valencian Bronze Age', -2200, -1501, [(-0.6, 39.2, 120)])
N('Cogotas culture', -1700, -851, [(-4.7, 40.9, 220), (-3.0, 41.0, 170), (-3.3, 39.0, 150), (-0.8, 41.5, 150), (-2.0, 37.8, 150)])
N('Castro culture', -900, -1, [(-8.2, 42.6, 170), (-6.5, 43.2, 130)])
N('Iberians', -700, -1, [(-0.5, 39.5, 150), (1.0, 41.5, 130), (-2.0, 38.2, 130), (-3.5, 37.5, 120)])
N('Celtiberians', -600, -1, [(-2.5, 41.3, 160), (-4.0, 40.5, 150)])
N('Lusitanians', -600, -1, [(-8.0, 39.8, 160), (-6.5, 39.5, 130)])
N('Talaiotic culture', -1000, -124, [(2.9, 39.6, 60), (4.1, 39.95, 30)], small=True)

# ---- Italy and the islands
N('Rinaldone culture', -3500, -2201, [(12.0, 42.5, 130), (13.0, 41.8, 110)])
N('Remedello culture', -3400, -2401, [(10.3, 45.4, 140), (8.5, 45.2, 110), (12.0, 45.7, 110)])
N('Gaudo culture', -3500, -2501, [(14.9, 40.4, 120), (16.5, 40.0, 110)])
N('Laterza culture', -3000, -2001, [(16.8, 40.6, 120), (15.6, 41.2, 90)])
N('Polada culture', -2200, -1601, [(10.5, 45.5, 120), (12.0, 45.8, 100), (8.8, 45.5, 100)])
N('Proto-Apennine culture', -2200, -1701, [(13.0, 42.0, 160), (15.5, 40.5, 150), (12.0, 43.3, 120)])
N('Terramare culture', -1700, -1151, [(10.8, 44.7, 120), (11.8, 45.0, 100), (9.7, 45.1, 90)])
N('Apennine culture', -1700, -1151, [(13.0, 42.0, 160), (15.5, 40.5, 150), (12.0, 43.3, 120), (16.5, 39.0, 120)])
N('Protovillanovan culture', -1200, -901, [(11.5, 43.5, 170), (11.3, 44.5, 120), (13.5, 41.8, 150), (16.0, 40.3, 150)])
N('Villanovan culture', -900, -701, [(11.3, 43.3, 130), (11.35, 44.5, 90), (14.3, 40.9, 60)])
N('Latins', -1000, -501, [(12.65, 41.75, 45), (12.48, 41.89, 25)])
N('Sabines', -1000, -291, [(12.75, 42.25, 45)])
N('Umbrians', -900, -1, [(12.6, 43.0, 60)])
N('Picenes', -900, -1, [(13.4, 43.3, 65)])
N('Samnites', -800, -1, [(14.6, 41.4, 75)])
N('Volsci', -700, -1, [(13.2, 41.6, 40)])
N('Opici', -1000, -501, [(14.3, 40.9, 55)])
N('Oenotrians', -1000, -301, [(16.2, 39.3, 100), (15.8, 40.3, 70)])
N('Messapians', -1000, -1, [(17.9, 40.4, 75), (16.5, 41.0, 70)])
N('Ligurians', -1000, -1, [(8.8, 44.4, 90), (7.3, 44.0, 90), (9.9, 44.2, 60)])
N('Veneti', -1000, -1, [(12.0, 45.6, 80)])
N('Raetians', -900, -1, [(11.0, 46.5, 90)])
N('Golasecca culture', -900, -401, [(8.7, 45.7, 70)])
N('Sicels', -1200, -1, [(14.6, 37.5, 90)])
N('Sicani', -1200, -1, [(13.4, 37.6, 70)])
N('Elymians', -1200, -1, [(12.7, 37.9, 35)])
N('Serraferlicchio culture', -3000, -2501, [(14.0, 37.4, 120)])
N('Castelluccio culture', -2200, -1451, [(14.6, 37.4, 120), (13.4, 37.6, 90)])
N('Ozieri culture', -4000, -3201, [(9.0, 40.0, 130)])
N('Abealzu-Filigosa culture', -3200, -2701, [(9.0, 40.0, 130)])
N('Monte Claro culture', -2700, -2201, [(9.0, 40.0, 130)])
N('Bonnanaro culture', -2200, -1601, [(9.0, 40.0, 130)])
N('Nuragic civilization', -1600, -1, [(9.0, 40.0, 130)])
N('Torrean civilization', -1600, -801, [(9.0, 42.0, 90)])
N('Maltese temple builders', -3600, -2501, [(14.45, 35.9, 25)], small=True)
N('Tarxien Cemetery culture', -2400, -1501, [(14.45, 35.9, 25)], small=True)

# ---- The Aegean and the Balkans
N('Aegean Neolithic farmers', -6500, -3201, [(22.5, 37.8, 130), (23.2, 38.4, 120), (22.3, 39.5, 120), (21.2, 39.6, 100), (25.3, 37.0, 90), (24.9, 35.2, 70)])
N('Early Helladic culture', -3200, -2101, [(22.5, 37.8, 130), (23.2, 38.4, 120), (22.3, 39.5, 120), (21.2, 39.6, 100)])
N('Middle Helladic culture', -2100, -1601, [(22.5, 37.8, 130), (23.2, 38.4, 120), (22.3, 39.5, 120), (21.2, 39.6, 100)])
N('Cycladic culture', -3200, -2001, [(25.3, 37.0, 90), (24.9, 37.6, 60), (25.4, 36.6, 50)], small=True)
N('Early Minoan culture', -3100, -1951, [(24.9, 35.2, 70), (24.0, 35.4, 50), (26.0, 35.1, 50)])
N('Thessalians and Epirotes', -1600, -1101, [(22.3, 39.5, 120), (21.2, 39.6, 100)])
N('Cernavodă culture', -4000, -3201, [(28.0, 44.4, 130), (26.5, 43.8, 120)])
N('Ezero culture', -3300, -2701, [(25.6, 42.4, 150), (27.0, 42.8, 120), (23.6, 42.6, 110)])
N('Coțofeni culture', -3500, -2501, [(23.5, 45.0, 170), (22.5, 46.3, 140), (21.5, 44.3, 120)])
N('Vučedol culture', -3000, -2201, [(19.0, 45.3, 150), (17.5, 45.3, 120)])
N('Cetina culture', -2500, -1601, [(16.5, 43.6, 120), (18.5, 42.8, 110)])
N('Glina culture', -2600, -1801, [(25.5, 44.5, 150), (27.5, 44.5, 120)])
N('Schneckenberg culture', -2600, -2001, [(25.6, 45.7, 90)])
N('Monteoru culture', -2100, -1601, [(26.6, 45.3, 110)])
N('Otomani culture', -2100, -1401, [(22.0, 47.5, 120), (21.0, 48.5, 100)])
N('Wietenberg culture', -2000, -1501, [(24.0, 46.3, 120)])
N('Vatin culture', -2000, -1501, [(20.5, 45.3, 110)])
N('Balkan Bronze Age peoples', -2700, -1201, [(25.6, 42.4, 150), (27.0, 42.8, 120), (23.6, 42.6, 110), (21.5, 42.0, 120), (20.0, 43.8, 110)])
N('Belegiš culture', -1500, -1001, [(20.3, 45.0, 110)])
N('Thracians', -1200, -1, [(25.0, 42.5, 190), (26.5, 41.5, 120), (27.5, 43.3, 140), (23.5, 42.0, 120)])
N('Illyrians', -1000, -1, [(19.5, 42.0, 170), (16.5, 44.0, 150), (18.5, 44.2, 130), (14.8, 45.3, 90)])
N('Paeonians', -1000, -301, [(22.0, 41.5, 80)])
N('Getae', -600, -1, [(27.0, 44.2, 130), (25.0, 44.0, 120)])
N('Dacians', -600, -1, [(24.0, 46.0, 190), (22.5, 45.0, 140), (26.5, 46.8, 140)])
N('Pannonians', -1000, -1, [(18.0, 46.3, 160), (19.5, 47.3, 130)])

# ---- Anatolia, the Caucasus, the Levant, and Arabia
N('Anatolian farmers', -6000, -3001, [(32.5, 38.5, 220), (35.0, 40.0, 200), (29.5, 38.0, 180), (37.5, 38.5, 150)])
N('Hattians', -3000, -1951, [(34.6, 40.0, 150), (36.0, 40.8, 110), (33.5, 39.0, 110)])
N('Yortan culture', -3000, -2501, [(27.9, 39.3, 110)])
N('Beycesultan culture', -3000, -2001, [(29.7, 38.2, 130)])
N('Luwians', -2300, -1201, [(29.5, 37.5, 170), (32.5, 37.5, 150), (34.5, 37.2, 100), (28.0, 38.5, 110)])
N('Kaskians', -1500, -1001, [(35.0, 41.3, 110), (36.8, 41.0, 90)])
N('Phrygians', -1180, -901, [(31.5, 39.5, 150), (30.0, 39.0, 120)])
N('Mushki', -1200, -801, [(39.5, 38.6, 120)])
N('Lycians', -1200, -1, [(29.5, 36.5, 70)])
N('Carians', -1200, -1, [(27.8, 37.3, 70)])
N('Pisidians', -1000, -1, [(30.8, 37.6, 70)])
N('Mysians', -1000, -1, [(28.0, 39.8, 80)])
N('Bithynians', -700, -1, [(30.0, 40.5, 90)])
N('Paphlagonians', -1000, -1, [(33.5, 41.4, 90)])
N('Kura-Araxes culture', -3500, -2001, [(44.5, 40.2, 140), (44.8, 41.7, 120), (46.8, 40.4, 120), (41.3, 39.9, 130), (46.3, 38.1, 120),
                                        (43.3, 38.6, 100), (39.3, 38.7, 80, -3000, -2001)])
N('Trialeti culture', -2200, -1501, [(44.2, 41.6, 140), (45.5, 41.0, 110)])
N('Lchashen-Metsamor culture', -1500, -801, [(44.6, 40.3, 150), (46.5, 40.0, 110)])
N('Colchian culture', -1700, -501, [(42.0, 42.2, 140)])
N('Nairi', -1300, -861, [(43.0, 38.6, 150), (42.0, 38.4, 120)])
N('Diauehi', -1200, -761, [(42.0, 40.3, 120)])
N('Canaanites', -3500, -3001, [(35.3, 32.0, 90), (35.8, 33.5, 80), (36.5, 35.3, 100)])
N('Gawra culture', -4000, -3101, [(43.2, 36.4, 110), (44.0, 36.2, 80)])
N('Ninevite 5 culture', -3000, -2501, [(42.5, 36.5, 150), (41.0, 36.8, 120), (43.5, 36.3, 110)])
N('Amorites', -2500, -1601, [(39.0, 35.0, 190), (38.0, 33.7, 170), (40.5, 34.0, 150)])
N('Arameans', -1200, -701, [(39.5, 35.2, 180), (40.8, 36.0, 150), (37.5, 34.0, 150), (38.5, 36.5, 120)])
N('Israelites', -1200, -1001, [(35.25, 32.1, 50), (35.15, 31.65, 40), (35.45, 32.75, 35)])
N('Shasu', -1500, -1201, [(35.5, 30.5, 120)])
N('Edomites', -1200, -553, [(35.6, 30.6, 70)])
N('Moabites', -1200, -582, [(35.75, 31.35, 45)])
N('Ammonites', -1200, -582, [(35.9, 31.95, 40)])
N('Midianites', -1300, -901, [(35.5, 28.0, 120)])
N('Qedarites', -900, -401, [(38.5, 29.5, 240)])
N('Libyans', -3500, -701, [(23.0, 32.0, 180), (26.5, 31.2, 150), (20.5, 31.5, 120), (25.5, 29.2, 110)])
N('Proto-Berbers', -3500, -1501, [(2.0, 35.5, 300), (-6.0, 33.5, 300), (9.5, 35.0, 200), (-1.0, 34.5, 250), (14.0, 32.0, 200)])

# ---- Mesopotamia, Iran, and Central Asia
N('Gutians', -2300, -2101, [(46.0, 35.3, 110)])
N('Lullubi', -2400, -1901, [(45.4, 35.6, 90)])
N('Hurrians', -2600, -1551, [(39.0, 37.8, 150), (42.5, 37.4, 130), (44.0, 36.7, 110)])
N('Kassites', -1800, -1501, [(47.5, 34.0, 120)])
N('Zagros highlanders', -3500, -2401, [(46.0, 35.3, 120), (47.5, 34.0, 120), (45.4, 35.6, 90)])
N('Iranian plateau farmers', -3500, -1501, [(51.4, 34.0, 250), (54.4, 36.2, 200), (58.5, 33.5, 250), (48.1, 34.5, 130)])
N('Namazga culture', -3500, -2301, [(59.5, 37.3, 140), (60.5, 37.0, 120), (58.4, 38.0, 100)])
N('Helmand culture', -3200, -2101, [(61.3, 30.6, 140), (65.5, 31.9, 130), (62.5, 31.5, 120)])
N('Oxus Civilization', -2300, -1701, [(62.2, 38.2, 150), (66.6, 36.9, 140), (67.0, 37.6, 120)])
N('Yaz culture', -1500, -801, [(61.8, 37.6, 150), (66.5, 37.0, 150)])
N('Medes', -900, -616, [(48.5, 34.8, 190), (50.0, 35.5, 150)])
N('Mannaeans', -850, -616, [(46.0, 36.9, 130)])
N('Persians', -900, -551, [(52.5, 30.0, 180), (53.5, 29.5, 150)])
N('Bactrians', -800, -551, [(66.6, 36.7, 160)])
N('Sogdians', -800, -551, [(66.9, 39.6, 160)])
N('Chorasmians', -800, -551, [(60.5, 41.5, 150)])
N('Arachosians', -800, -551, [(65.7, 31.6, 150)])
N('Drangians', -800, -551, [(61.7, 31.0, 130)])
N('Arians', -800, -551, [(62.2, 34.35, 140)])
N('Parthians', -800, -551, [(58.0, 37.0, 140)])
N('Sakas', -800, -1, [(75.0, 44.0, 300), (80.0, 43.0, 250), (70.0, 41.0, 200), (93.6, 51.8, 160), (85.0, 49.0, 250), (70.0, 47.0, 250)])
N('Massagetae', -600, -1, [(61.5, 44.0, 250)])
N('Steppe hunter-herders', -3100, -2001, [(67.0, 50.0, 350), (73.0, 48.0, 300), (60.0, 48.0, 300)])
N('Kelteminar culture', -5500, -3001, [(60.0, 42.5, 250), (64.0, 41.0, 200)])
N('Botai culture', -3700, -3101, [(67.1, 53.3, 250), (72.0, 52.5, 200)])
N('Afanasievo culture', -3300, -2501, [(91.5, 53.7, 170), (86.5, 51.5, 170), (88.0, 50.0, 120)])
N('Okunev culture', -2500, -1801, [(91.0, 54.0, 170), (89.5, 51.5, 140)])
N('Chemurchek culture', -2750, -1901, [(88.0, 47.0, 200), (92.0, 47.5, 200)])
N('Andronovo culture', -2000, -1151, [(62.0, 51.5, 350), (70.0, 51.0, 350), (78.0, 50.0, 300), (85.0, 52.0, 250), (65.0, 46.0, 250), (73.0, 44.0, 220)])
N('Tagar culture', -800, -1, [(91.5, 54.0, 170)])
N('Deer stone-khirigsuur complex', -1300, -701, [(101.0, 48.0, 350), (95.0, 48.5, 250), (106.0, 47.0, 250)])
N('Slab-grave culture', -1100, -301, [(112.0, 49.0, 280), (108.0, 51.0, 200)])
N('Mongolian steppe hunter-gatherers', -6000, -1501, [(103.0, 47.0, 450), (112.0, 46.0, 400), (96.0, 48.0, 350)])

# ---- South Asia
N('Early Harappan cultures', -3500, -2601, [(68.5, 27.0, 180), (71.0, 29.5, 170), (72.9, 30.6, 150), (74.1, 29.5, 150), (67.0, 29.5, 150), (70.5, 23.5, 120)])
N('Late Harappan cultures', -1900, -1301, [(72.9, 30.6, 170), (68.5, 27.0, 170), (71.0, 22.5, 170), (77.0, 29.5, 150)])
N('Ochre Coloured Pottery culture', -2000, -1501, [(78.0, 28.0, 200), (79.5, 27.0, 170)])
N('Vedic tribes', -1500, -601, [(73.5, 31.0, 200), (75.5, 30.0, 180), (71.8, 33.8, 150), (77.5, 28.5, 150, -1500, -1101)])
N('Ahar-Banas culture', -3000, -1501, [(73.8, 24.8, 170)])
N('Malwa culture', -1700, -1201, [(75.8, 22.7, 190)])
N('Jorwe culture', -1400, -701, [(74.5, 19.0, 220), (76.5, 20.0, 180)])
N('Southern Neolithic culture', -3000, -1201, [(76.9, 15.2, 220), (78.5, 16.0, 200), (78.0, 13.0, 180)])
N('Iron Age megalith cultures', -1200, -1, [(77.0, 14.0, 300), (78.5, 11.0, 250), (80.0, 17.0, 250)])
N('South Asian foragers', -10000, -2001, [(80.0, 21.0, 350), (85.0, 23.0, 300), (78.0, 18.0, 300)])
N('Balangoda culture', -10000, -1001, [(80.7, 7.5, 160)])

# ---- East Asia
N('Karuo culture', -3300, -2101, [(97.2, 31.1, 160)])
N('Yangshao culture', -5000, -3001, [(109.0, 34.3, 200), (111.5, 34.8, 200), (113.5, 34.8, 180), (112.0, 37.5, 170), (107.0, 34.5, 150)])
N('Majiayao culture', -3300, -2001, [(103.8, 35.6, 200), (101.8, 36.6, 150), (105.8, 35.0, 150)])
N('Qijia culture', -2200, -1601, [(103.5, 35.8, 190), (101.5, 36.5, 150), (105.5, 35.5, 150)])
N('Siba culture', -1900, -1501, [(100.5, 38.9, 170)])
N('Qiang', -1300, -1, [(101.8, 36.5, 200), (103.5, 35.0, 170)])
N('Rong', -1046, -601, [(106.5, 35.3, 150), (105.5, 34.5, 150)])
N('Di', -800, -401, [(112.5, 38.5, 150), (114.5, 38.0, 120)])
N('Hongshan culture', -4700, -2901, [(119.5, 41.8, 170), (121.0, 41.5, 120)])
N('Xiaoheyan culture', -2900, -2201, [(119.5, 41.8, 170), (121.0, 41.5, 120)])
N('Lower Xiajiadian culture', -2200, -1401, [(119.0, 42.0, 170), (117.5, 40.5, 120), (121.0, 41.5, 120)])
N('Upper Xiajiadian culture', -1000, -601, [(118.5, 42.5, 170), (120.5, 41.8, 120)])
N('Dawenkou culture', -4100, -2601, [(117.5, 35.7, 180), (118.8, 35.5, 150), (116.8, 34.2, 150)])
N('Longshan culture', -3000, -1901, [(117.5, 36.3, 170), (119.0, 36.0, 150), (113.0, 34.5, 170), (108.5, 34.5, 160), (111.5, 36.8, 150), (115.5, 35.0, 150)])
N('Yueshi culture', -1900, -1501, [(118.5, 36.2, 170), (120.5, 36.8, 110)])
N('Dongyi', -1500, -501, [(119.5, 36.5, 150), (118.5, 34.0, 150), (117.0, 33.0, 130)])
N('Qujialing culture', -3300, -2501, [(112.8, 30.6, 190), (111.5, 30.3, 150), (113.5, 29.5, 150)])
N('Shijiahe culture', -2500, -1901, [(112.8, 30.6, 190), (111.5, 30.3, 150), (113.5, 29.5, 150)])
N('Songze culture', -3900, -3301, [(120.5, 31.2, 150)])
N('Guangfulin culture', -2200, -1901, [(120.5, 31.0, 150)])
N('Maqiao culture', -1900, -1201, [(120.5, 31.0, 150), (119.5, 30.0, 110)])
N('Hundred Yue', -1200, -1, [(120.0, 30.5, 170, -1200, -751), (119.0, 26.5, 200), (113.5, 23.5, 250), (109.0, 23.0, 250), (116.0, 28.5, 180), (112.5, 27.5, 200)])
N('Wucheng culture', -1500, -1201, [(115.5, 28.3, 150)])
N('Jōmon culture', -14000, -2001, [(131.0, 32.5, 150), (133.5, 34.3, 170), (137.0, 35.5, 180), (140.0, 37.5, 200), (140.8, 40.7, 170), (143.0, 43.3, 200)])
N('Late Jōmon culture', -2000, -1501, [(131.0, 32.5, 150), (133.5, 34.3, 170), (137.0, 35.5, 180), (140.0, 37.5, 200), (140.8, 40.7, 170)])
N('Yayoi culture', -900, -1, [(130.4, 33.5, 110)])
N('Jeulmun pottery culture', -8000, -1501, [(127.0, 37.0, 200), (128.5, 35.8, 150), (126.5, 39.5, 170), (129.0, 41.5, 150)])
N('Mumun pottery culture', -1500, -301, [(127.0, 37.0, 200), (128.5, 35.8, 150), (126.5, 39.5, 170), (129.0, 41.5, 150)])
N('Amur hunter-gatherers', -10000, -1501, [(128.0, 48.0, 350), (134.0, 46.0, 250), (125.0, 44.0, 250)])
N('Hoabinhian foragers', -10000, -2001, [(101.0, 17.0, 350), (104.0, 20.0, 250), (105.5, 13.0, 250), (101.5, 4.5, 250), (97.5, 21.0, 250), (108.0, 23.0, 220)])
N('Island Southeast Asian foragers', -40000, -2001, [(114.0, 1.0, 450), (101.5, 0.0, 350), (110.0, -7.3, 250), (120.3, -2.0, 250), (122.0, 12.0, 300), (125.0, 8.0, 200)])
N('Austronesians', -2200, -1001, [(121.3, 16.5, 200)])
N('Lapita culture', -1350, -501, [(150.5, -3.0, 150), (168.3, -17.7, 90, -1000, -501), (178.0, -17.8, 120, -900, -501),
                                  (-175.2, -21.2, 60, -850, -501), (-172.0, -13.8, 60, -850, -501), (166.0, -22.0, 120, -1100, -501)], small=True)

# ---- Africa
N('Buto-Maadi culture', -3900, -3301, [(31.0, 30.8, 130), (31.25, 29.95, 60)], nile=True)
N('Naqada culture', -3300, -3101, [(31.0, 30.8, 130), (31.25, 29.95, 60)], nile=True)
N('A-Group culture', -3800, -2801, [(32.6, 23.3, 70), (32.0, 22.7, 70), (31.6, 22.0, 70)], nile=True)
N('C-Group culture', -2400, -1551, [(32.6, 23.3, 70), (32.0, 22.7, 70), (31.6, 22.0, 70)], nile=True)
N('Pre-Kerma culture', -3500, -2501, [(30.4, 19.6, 90), (30.5, 19.1, 70), (30.6, 20.6, 60)], nile=True)
N('Medjay', -2300, -1501, [(34.0, 22.0, 180), (33.5, 24.5, 120)])
N('Gash Group', -3000, -1501, [(36.4, 15.45, 150)])
N('Ethiopian highland foragers', -10000, -1501, [(38.5, 9.5, 300), (38.7, 13.0, 200), (36.5, 7.5, 200)])
N('Savanna Pastoral Neolithic', -3000, -701, [(36.0, -1.0, 250), (35.3, 0.5, 220), (36.5, -3.5, 220), (37.5, 2.5, 220, -3000, -1501)])
N('Eastern African foragers', -10000, -1, [(34.0, -5.0, 450), (38.0, -8.0, 400), (30.0, -3.0, 400), (37.0, -1.0, 350, -10000, -3001), (40.0, 2.0, 400),
                                           (32.0, 3.0, 350), (36.0, -11.0, 350)])
N('Central African foragers', -10000, -1, [(22.0, -1.0, 550), (16.0, 1.0, 400, -10000, -1501), (27.0, 1.0, 450), (20.0, -5.0, 450), (25.0, -6.0, 400, -10000, -1001),
                                           (13.5, -2.0, 350, -10000, -2001), (18.0, 4.5, 350), (24.0, 4.0, 350), (15.0, -6.5, 300, -10000, -1201)])
N('Bantu', -3500, -1, [(10.0, 6.0, 200), (9.0, 5.0, 180), (11.5, 4.0, 180, -2500, -1), (11.5, 0.5, 220, -2000, -1), (13.5, -2.0, 220, -1800, -1),
                       (16.0, 1.0, 250, -1500, -1), (13.5, -4.5, 200, -1200, -1), (19.0, 2.0, 250, -1000, -1), (30.5, -1.5, 220, -800, -1),
                       (33.0, -2.5, 200, -600, -1)])
N('Nigerian farmers', -3500, -1001, [(7.5, 8.0, 250), (4.0, 8.5, 250), (9.5, 10.5, 200)])
N('Nok culture', -1000, -1, [(8.0, 9.5, 170), (7.0, 8.5, 130)])
N('Kintampo complex', -2500, -1401, [(-1.7, 8.0, 200), (-0.5, 7.0, 150)])
N('West African foragers', -10000, -1501, [(-1.7, 8.0, 330), (-5.0, 7.0, 330), (-9.0, 8.5, 330), (-12.5, 11.5, 300), (2.0, 11.0, 330), (-4.0, 13.0, 300)])
N('West African cereal farmers', -1500, -1, [(-1.7, 8.0, 250), (-5.0, 7.0, 250), (-9.0, 8.5, 250), (-12.5, 11.5, 200), (2.0, 11.0, 250),
                                             (-4.0, 13.5, 300), (4.5, 8.5, 250), (-7.5, 12.0, 300)])
N('Dhar Tichitt culture', -2200, -401, [(-9.5, 18.4, 170), (-7.0, 17.0, 130)])
N('Khoisan', -50000, -1, [(20.0, -22.0, 600), (25.0, -28.0, 500), (17.0, -17.0, 450), (30.0, -20.0, 450), (33.0, -14.0, 400), (27.0, -14.0, 400),
                          (20.0, -12.0, 400, -50000, -1001), (35.0, -22.0, 300), (19.5, -32.0, 350), (24.0, -18.0, 450), (28.5, -24.0, 450)])

# ---- The Americas
N('Watson Brake mound builders', -3500, -2801, [(-92.2, 32.4, 90)])
N('Poverty Point culture', -1700, -1101, [(-91.4, 32.6, 140)])
N('Adena culture', -800, -1, [(-82.5, 39.0, 180)])
N('Shell Mound Archaic', -5000, -1001, [(-86.5, 37.2, 150), (-87.5, 34.8, 120)])
N('Old Copper Complex', -4000, -1001, [(-88.0, 46.0, 250), (-89.5, 44.0, 150)])
N('Saqqaq culture', -2500, -801, [(-51.0, 68.0, 250), (-52.5, 65.0, 200)])
N('Casimiroid peoples', -4000, -1, [(-79.0, 22.0, 300), (-71.0, 19.0, 200), (-66.5, 18.2, 90, -3500, -1)])
N('Mokaya', -1900, -1001, [(-92.4, 14.9, 90)])
N('Zapotecs', -1500, -501, [(-96.7, 17.0, 110)])
N('Tlatilco culture', -1200, -201, [(-99.2, 19.5, 90)])
N('Preclassic Maya', -1000, -248, [(-90.0, 16.6, 120), (-88.6, 18.0, 120), (-89.5, 20.5, 180, -800, -248), (-91.5, 15.0, 120, -800, -248), (-89.9, 17.7, 120)])
N('Puerto Hormiga culture', -3800, -2701, [(-75.5, 10.0, 120)])
N('Kotosh religious tradition', -2300, -1201, [(-76.3, -9.9, 90), (-77.2, -9.6, 80)])
N('Sechín culture', -1800, -901, [(-78.3, -9.47, 60)])
N('Cupisnique culture', -1500, -501, [(-79.0, -7.5, 130), (-78.8, -6.7, 100)])
N('Chavín culture', -900, -201, [(-77.2, -9.6, 120), (-77.8, -9.0, 100), (-76.3, -9.9, 90)])
N('Paracas culture', -800, -101, [(-76.0, -14.0, 120), (-75.5, -14.8, 90)])
N('Machalilla culture', -1800, -1301, [(-80.6, -1.4, 110)])
N('Wankarani culture', -1800, -1, [(-67.6, -17.5, 150)])
N('Chiripa culture', -1500, -101, [(-68.6, -16.7, 80)])

# Source shapes out of their time: (name, first snapshot, last snapshot) within which they are dropped
DROP = [('Urnfield cultures', -750, -500), ('Bantu', -3500, -500), ('Khoisan', -3500, -500), ('West African cereal farmers', -3500, -500), ('Hunters-gatherers', -3500, -500),
        ('Ainu', -3500, -1751), ('Austronesians', -3500, -2001), ('Urnfield cultures', -3500, -1301), ('La Tène culture', -3500, -451),
        ('El Paraiso', -1250, -500), ('Anatolian tribes', -3500, -500), ('Catacomb culture', -3500, -500), ('Yamnaya culture', -3500, -500),
        ('Karasuk culture', -800, -500), ('N. European Bronze Age cultures', -3500, -500), ('Lusatian culture', -3500, -500),
        ('Poverty point culture', -3500, -500), ('Adena Culture', -3500, -500), ('Chernoles culture', -3500, -500),
        ('Dravidians', -3500, -2001)]
# Source shapes of long-lived peoples, copied into earlier snapshots that lack them: (name, from source year, into snapshots first..last)
COPY = [('Paleo-Siberian hunter-gatherers', -2000, -3500, -2250), ('Finno-Ugric taiga hunter-gatherers', -2000, -3500, -2250),
        ('Archaic Amerindian hunter-gatherers', -2000, -3500, -2250), ('Mesoamerican hunter-gatherers and maïze farmers', -2000, -3500, -2250),
        ('Saharan pastoral nomads', -2000, -3500, -2250), ('Arctic marine mammal hunters', -2000, -2500, -2250),
        ('Papuan neolithic farmers', -1500, -3500, -1750), ('Eastern North American hunter-gatherers', -1500, -3500, -1750),
        ('Plain bison hunters', -1500, -3500, -1750), ('Desert hunter-gatherers', -1500, -3500, -1750),
        ('Plateau fichers and hunter gatherers', -1500, -3500, -1750), ('North American Pacific foraging, hunting and fishing peoples', -1500, -3500, -1750),
        ('Subarctic forest hunter-gatherers', -1500, -3500, -1750), ('Caribbean hunter-gatherers', -1500, -3500, -1750),
        ('Saami', -1500, -1250, -500)]

# ---------------------------------------------------------------- geometry
def clean(g):
    if g is None or g.is_empty: return None
    g = make_valid(g)
    if g.geom_type == 'GeometryCollection':
        g = unary_union([p for p in g.geoms if p.geom_type in ('Polygon', 'MultiPolygon')])
    return None if g.is_empty or g.geom_type not in ('Polygon', 'MultiPolygon') else g

def wobble(x, y):
    dx = 0.05 * (math.sin(1.9 * x + 0.7 * y + 0.3) + 0.6 * math.sin(4.1 * x - 2.3 * y + 1.7) + 0.3 * math.sin(7.7 * y + 2.9 * x))
    dy = 0.05 * (math.sin(1.3 * x - 1.7 * y + 2.1) + 0.6 * math.sin(3.7 * y + 2.9 * x + 0.4) + 0.3 * math.sin(8.3 * x - 1.1 * y))
    return x + dx, y + dy

def warp(poly):
    if poly.geom_type == 'MultiPolygon': return unary_union([warp(p) for p in poly.geoms])
    poly = poly.segmentize(0.08)
    return Polygon([wobble(*c) for c in poly.exterior.coords], [[wobble(*c) for c in r.coords] for r in poly.interiors])

def disk(lon, lat, km):
    d = Point(lon, lat).buffer(km / 111.0, 40)
    return affinity.scale(d, xfact=1 / max(0.2, math.cos(math.radians(lat))), yfact=1, origin=(lon, lat))

def km_between(a, b):
    return 111.0 * math.hypot((b[0] - a[0]) * math.cos(math.radians((a[1] + b[1]) / 2)), b[1] - a[1])

def links(seeds, limit):
    edges = sorted((km_between(seeds[i], seeds[j]), i, j) for i in range(len(seeds)) for j in range(i + 1, len(seeds)))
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

def sq_km(g): return sum(p.area * 12392.0 * math.cos(math.radians(p.centroid.y)) for p in (g.geoms if g.geom_type == 'MultiPolygon' else [g]))

land = clean(unary_union([clean(shape(f['geometry'])) for f in json.load(open(LAND))['features'] if f.get('geometry')]))
land_parts = list(land.geoms) if land.geom_type == 'MultiPolygon' else [land]
land_tree = STRtree(land_parts)
def on_land(g):
    hits = [land_parts[i] for i in land_tree.query(g)]
    return clean(g.intersection(unary_union(hits))) if hits else None
nile_lines = [shape(f['geometry']) for f in json.load(open(RIVERS))['features'] if (f['properties'].get('name') or '') == 'Nile']
nile = unary_union(nile_lines).intersection(box(28, 14, 34, 32)).buffer(0.22)
delta = Polygon([(29.85, 31.05), (30.25, 31.6), (31.0, 31.7), (31.9, 31.6), (32.4, 31.25), (32.2, 30.55), (31.55, 30.05),
                 (31.25, 29.9), (30.95, 30.05), (30.4, 30.45), (29.9, 30.8)])
NILE = clean(unary_union([nile, delta, disk(30.75, 29.35, 38)]))

def draw(y):
    """The curated peoples in force in year y, as {name: geometry}."""
    act = []
    for name, f, t, seeds, o in PEOPLES:
        if not f <= y <= t: continue
        for s in seeds:
            sf, st = (s[3], s[4]) if len(s) == 5 else (f, t)
            if sf <= y <= st: act.append((name, s[0], s[1], s[2], o))
    if not act: return {}
    # two peoples seeded on the same spot (a homeland shared in the same years) are set a little apart
    seen = set(); moved = []
    for name, lon, lat, km, o in act:
        while (round(lon, 2), round(lat, 2)) in seen: lon += 0.12; lat += 0.08
        seen.add((round(lon, 2), round(lat, 2))); moved.append((name, lon, lat, km, o))
    act = moved
    pts = [Point(lon, lat) for _, lon, lat, _, _ in act]
    cells = voronoi_diagram(MultiPoint(pts), envelope=box(-200, -70, 200, 90))
    by = {}
    for c in cells.geoms:
        k = next(i for i, p in enumerate(pts) if c.contains(p))
        name, lon, lat, km, o = act[k]
        piece = c.intersection(disk(lon, lat, km))
        d = by.setdefault(name, {'cells': [], 'pieces': [], 'seeds': [], 'o': o})
        d['cells'].append(c); d['pieces'].append(piece); d['seeds'].append((lon, lat, km))
    out = {}
    for name, d in by.items():
        sd = d['seeds']
        caps = [unary_union([disk(sd[i][0], sd[i][1], 0.6 * sd[i][2]), disk(sd[j][0], sd[j][1], 0.6 * sd[j][2])]).convex_hull
                for i, j in links([(a, b) for a, b, _ in sd], 450)]
        cell = unary_union(d['cells'])
        g = unary_union(d['pieces'] + [cp.intersection(cell) for cp in caps])
        g = clean(warp(clean(g.buffer(0.15, join_style=1).buffer(-0.15, join_style=1))))
        if g is None: continue
        g = clean(g.intersection(cell.buffer(0.02)))
        if g is None: continue
        if d['o'].get('nile'): g = clean(g.intersection(NILE))
        if g is None: continue
        g = on_land(g)
        if g is None: continue
        out[name] = (g, d['o'])
    return out

# ---------------------------------------------------------------- snapshots
idx = json.load(open(f'{PDIR}/praw_index.json'))
src_years = sorted(y for y, n in idx)
src = {y: json.load(open(f'{PDIR}/praw_{y}.geojson'))['features'] for y in src_years}
def base_year(y):
    earlier = [s for s in src_years if s <= y]
    return earlier[-1] if earlier else src_years[0]

small_ok = sorted({name for name, f, t, seeds, o in PEOPLES if o.get('small')})
report = []
for y in SNAPS:
    feats = [f for f in src[base_year(y)] if not any(n == f['properties']['n'] and a <= y <= b for n, a, b in DROP)]
    have = {f['properties']['n'] for f in feats}
    for n, sy, a, b in COPY:
        if a <= y <= b and n not in have:
            feats += [f for f in src[sy] if f['properties']['n'] == n]
    cur = draw(y)
    mine = clean(unary_union([g for g, o in cur.values()])) if cur else None
    out = []
    for f in feats:
        g = clean(shape(f['geometry']))
        if g is None: continue
        if mine is not None: g = clean(g.difference(mine))
        if g is None: continue
        n = f['properties']['n']
        if n in cur:   # the same people in the source and here: one shape
            cur[n] = (clean(unary_union([cur[n][0], g])), cur[n][1]); continue
        parts = [p for p in (g.geoms if g.geom_type == 'MultiPolygon' else [g]) if sq_km(p) > 2500]
        if parts: out.append({'type': 'Feature', 'properties': {'n': n}, 'geometry': mapping(unary_union(parts))})
    for n, (g, o) in cur.items():
        out.append({'type': 'Feature', 'properties': {'n': n}, 'geometry': mapping(g)})
    json.dump({'type': 'FeatureCollection', 'features': out}, open(f'{PDIR}/praw_{y}.geojson', 'w'))
    report.append((y, len(out), len(cur)))
    print(f'  {y}: {len(out)} peoples ({len(cur)} curated)', flush=True)

years = sorted(set(src_years) | set(SNAPS))
counts = {y: n for y, n in idx}
counts.update({y: n for y, n, _ in report})
json.dump([[y, counts[y]] for y in years], open(f'{PDIR}/praw_index.json', 'w'))
json.dump(small_ok, open(f'{PDIR}/small_ok.json', 'w'))
print('early peoples:', len(PEOPLES), 'curated;', len(SNAPS), 'snapshots rewritten or added')
