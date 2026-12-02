"""Build atlas/info/people.json from the people lists and the place table.

Each row: [name, from, to, role, lon, lat, rank, active]. Run from anywhere:
    python3 atlas/build/people/people.py
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
OUT = os.path.join(ROOT, 'atlas', 'info', 'people.json')

def lines(path):
    for n, raw in enumerate(open(path, encoding='utf-8'), 1):
        s = raw.strip()
        if s and not s.startswith('#'):
            yield n, s

places = {}
for n, s in lines(os.path.join(HERE, 'places.txt')):
    k, lon, lat = s.split('|')
    if k in places: sys.exit(f'places.txt:{n}: duplicate place {k}')
    places[k] = (float(lon), float(lat))

errors, rows, seen = [], [], {}
for f in sorted(x for x in os.listdir(HERE) if re.match(r'people_\d+\.txt$', x)):
    for n, s in lines(os.path.join(HERE, f)):
        at = f'{f}:{n}'
        parts = s.split('|')
        if len(parts) not in (6, 7): errors.append(f'{at}: {len(parts)} fields'); continue
        name, a, b, role, place, rank = parts[:6]
        active = len(parts) == 7
        if active and parts[6] != 'a': errors.append(f'{at}: seventh field must be "a"')
        if re.search('[\\u2013\\u2014]', s): errors.append(f'{at}: en or em dash')
        try: a, b, rank = int(a), int(b), int(rank)
        except ValueError: errors.append(f'{at}: bad number'); continue
        if a == 0 or b == 0: errors.append(f'{at}: there is no year 0')
        if a > b: errors.append(f'{at}: from after to')
        if rank not in (1, 2, 3): errors.append(f'{at}: rank {rank}')
        if not active and b < 2100 and not (15 <= b - a <= 105): errors.append(f'{at}: lifespan of {b - a} years')
        if place not in places: errors.append(f'{at}: unknown place {place}'); continue
        if role != role.strip() or role.endswith('.') or not role: errors.append(f'{at}: role "{role}"')
        key = (name, a)
        if key in seen: errors.append(f'{at}: duplicate of {seen[key]}')
        seen[key] = at
        lon, lat = places[place]
        rows.append([name, a, b, role, lon, lat, rank, 1 if active else 0])

if errors:
    print('\n'.join(errors)); sys.exit(1)
rows.sort(key=lambda r: (r[1], r[0]))
with open(OUT, 'w', encoding='utf-8') as fh:
    fh.write('[\n' + ',\n'.join(json.dumps(r, ensure_ascii=False, separators=(',', ':')) for r in rows) + '\n]\n')
print(f'{len(rows)} rows, {len(places)} places -> {os.path.relpath(OUT, ROOT)}')
