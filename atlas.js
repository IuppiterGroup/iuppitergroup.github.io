/* Orbis Terrarum: map engine. Content lives in atlas-data.js; geometry in atlas/data/.
   Borders come from dated shapes: every realm row carries the first and last year it held,
   so the map shows exactly the realms in force in the chosen year. */
(() => {
'use strict';
const $ = s => document.querySelector(s);
const START = -3500, END = 2024, DATA = 'atlas/data/';

EVENTS.forEach((e, i) => { e.id = i; e.lvl = e.lvl || 1; });
// realm cards and the wider chronicle load after the map (atlas/info/)
const INFO = 'atlas/info/';
let REALM_INFO = {}, PEOPLE = [], POP = {};

/* ---------- Time scale ---------- */
const SEG = [[-3500, -1000, 0, .27], [-1000, 500, .27, .55], [500, 1500, .55, .78], [1500, 2024, .78, 1]];
const y2t = y => { for (const [a, b, ta, tb] of SEG) if (y <= b) return ta + (Math.max(y, a) - a) / (b - a) * (tb - ta); return 1; };
const t2y = t => { for (const [a, b, ta, tb] of SEG) if (t <= tb) return a + (Math.max(t, ta) - ta) / (tb - ta) * (b - a); return END; };
const fmtYear = y => { y = Math.round(y); if (y === 0) y = 1; return y < 0 ? `${-y} B.C.` : `A.D. ${y}`; };
const fmtSpan = y => { y = Math.round(y); if (y === 0) y = 1; return y < 0 ? `${-y} B.C.` : `${y}`; };
const auc = y => { y = Math.round(y); if (y === 0) y = -1; if (y < -753 || y > 1453) return ''; return 'A.U.C. ' + (y < 0 ? 754 + y : 753 + y); };
const eraOf = y => (ERAS.find(e => y < e[1]) || ERAS[ERAS.length - 1])[2];
// Step sizes follow how finely the borders are recorded in each age.
const stepFor = y => y < -1200 ? 50 : y < -500 ? 25 : y < 1500 ? 10 : 5;
const snapYear = y => { const s = stepFor(y); let r = Math.round(y / s) * s; if (r === 0) r = y < 0 ? -1 : 1; return Math.max(START, Math.min(END, r)); };
const reduceMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;

/* ---------- Colors ---------- */
const PALETTE = ['#b8643f', '#5d7ea8', '#7a9850', '#b48a2c', '#87699f', '#3f8782', '#ad5a6c', '#6c7d3b', '#a3714a', '#4e6d98', '#97573a', '#5a8968', '#a9855a', '#78598a', '#3a789a', '#a6698a', '#8a7a3a', '#6a8aa6'];
const OVERRIDES = [
  [/holy roman/i, '#b08326'], [/\broman\b|\brome\b|byzant/i, '#a8302a'],
  [/\bqin\b|\bhan\b|\btang\b|\bsong\b|\bming\b|\bqing\b|\bsui\b|\bjin\b|jin empire|\bzhou\b|\bshang\b|\bxia\b|sinic|chinese|china\b|warring states|spring and autumn/i, '#d4aa35'],
  [/achaemenid|parthia|sasan|sassan|persia|safavid|qajar|afsharid|\bzand\b|pahlavi|\biran\b/i, '#b8662a'],
  [/mongol|golden horde|ilkhan|chagatai|\byuan\b|white horde|blue horde/i, '#5d6c84'],
  [/caliphate|umayyad|abbasid|fatimid|rashidun|ayyubid|mamluk/i, '#4a7843'], [/ottoman|turkey/i, '#3b6c66'],
  [/brit|united kingdom|england|english|anglo-egypt/i, '#d77a8c'], [/franc|french|frank|carolingian|merovingian/i, '#5265a2'],
  [/egypt|ptolem/i, '#8b993c'], [/spain|spanish|castil|new spain|viceroyalty of (peru|new granada|the r)/i, '#d08b52'],
  [/portug/i, '#5e9b88'], [/russia|muscov|moscow|novgorod|soviet/i, '#6e8e4d'], [/german|prussia/i, '#777d8e'],
  [/austria|habsburg/i, '#c9a8b8'], [/netherland|dutch|holland|batavia/i, '#de8838'], [/united states/i, '#8a6aa8'],
  [/japan/i, '#c25858'], [/carthag/i, '#6a5898'], [/alexander|macedon|seleucid|greek|athen|sparta|hellen/i, '#4e7eae'],
  [/assyria/i, '#7a5135'], [/babylon/i, '#a1673a'], [/akkad|\bur\b|sumer|city-states/i, '#9a7848'], [/hittite/i, '#8a597a'],
  [/maurya|gupta|mughal|maratha|delhi/i, '#994e85'], [/\binca\b/i, '#ae6f2e'], [/aztec|mexica/i, '#2f7e8e'],
  // de facto powers of recent wars, set apart from the states they divide
  [/^houthi/i, '#6e8a46'], [/^haftar/i, '#9b6b3a'], [/^rapid support/i, '#a8553a'], [/^resistance-held/i, '#5f8a62'],
  [/^wa state$/i, '#c2a23e'], [/^rojava$/i, '#c4a23a'], [/^islamic state$/i, '#4a4540'], [/^rebel-held/i, '#5f8a62'],
  [/^somaliland$/i, '#4f86ac'], [/^kurdistan region$|^iraqi kurdistan$/i, '#b89a3c'], [/^transnistria$/i, '#a0525a'],
  [/^abkhazia$|^south ossetia$/i, '#8a6a9a'], [/^republic of artsakh$/i, '#b06a4a']
];
const colorCache = new Map();
function colorFor(name) {
  if (colorCache.has(name)) return colorCache.get(name);
  let c = null;
  for (const [re, col] of OVERRIDES) if (re.test(name)) { c = col; break; }
  if (!c) { let h = 2166136261; for (let i = 0; i < name.length; i++) { h ^= name.charCodeAt(i); h = Math.imul(h, 16777619); } c = PALETTE[(h >>> 0) % PALETTE.length]; }
  colorCache.set(name, c); return c;
}
const rgb = hex => [1, 3, 5].map(i => parseInt(hex.slice(i, i + 2), 16));
const rgba = (hex, a) => { const [r, g, b] = rgb(hex); return `rgba(${r},${g},${b},${a})`; };
const shade = (hex, f) => { const [r, g, b] = rgb(hex).map(v => Math.round(v * (1 - f))); return `rgb(${r},${g},${b})`; };
const bare = n => n.replace(/^\(|\)$/g, '');

const C = {
  margin: '#e4d8bb', ocean: '#c9d8d2', ripple: '58,92,98', land: '#efe5c8', coast: '#4d4334', grat: 'rgba(70,90,92,.16)',
  river: '#5d8394', lake: '#c3d4cf', mount: '#8d6c48', border: 'rgba(72,48,30,.75)', inner: 'rgba(72,48,30,.28)', people: 'rgba(110,84,54,.42)',
  halo: 'rgba(240,231,205,.88)', peopleText: '#6a5640', sea: '#4c6b74', city: '#2f241a'
};

/* ---------- Canvas & projection ---------- */
const wrap = $('#mapwrap'), canvas = $('#map'), mainCtx = canvas.getContext('2d');
let ctx = mainCtx;
const overlays = [document.querySelector('.cartouche'), document.querySelector('.mapctl')];
let dpr = Math.min(2, window.devicePixelRatio || 1), W = 0, H = 0;
const proj = d3.geoNaturalEarth1().rotate([-10, 0]).scale(1000).translate([0, 0]).precision(0.25);
function toPath(geo) { const p = new Path2D(); d3.geoPath(proj, p)(geo); return p; }
const P = {};
const hasLS = 'letterSpacing' in CanvasRenderingContext2D.prototype;

function makeTexture() {
  const s = 256, c = document.createElement('canvas'); c.width = c.height = s;
  const g = c.getContext('2d'), img = g.createImageData(s, s);
  for (let i = 0; i < img.data.length; i += 4) {
    const n = 200 + Math.random() * 55; img.data[i] = n; img.data[i + 1] = n * .97; img.data[i + 2] = n * .9; img.data[i + 3] = Math.random() < .5 ? 22 : 0;
  }
  g.putImageData(img, 0, 0);
  g.strokeStyle = 'rgba(120,90,50,.06)';
  for (let i = 0; i < 40; i++) { g.beginPath(); const x = Math.random() * s, y = Math.random() * s; g.moveTo(x, y); g.quadraticCurveTo(x + Math.random() * 30 - 15, y + Math.random() * 30 - 15, x + Math.random() * 60 - 30, y + Math.random() * 60 - 30); g.stroke(); }
  return ctx.createPattern(c, 'repeat');
}
function hatchTile(color, kind) {
  const s = Math.round((kind === 'mount' ? 15 : 12) * dpr), c = document.createElement('canvas'); c.width = c.height = s;
  const g = c.getContext('2d'); g.strokeStyle = color; g.lineWidth = Math.max(1, dpr * .9); g.lineCap = 'round';
  if (kind === 'mount') {
    const m = (x, y) => { g.beginPath(); g.moveTo(x - 2.4 * dpr, y + 1.6 * dpr); g.lineTo(x, y - 1.8 * dpr); g.lineTo(x + 2.4 * dpr, y + 1.6 * dpr); g.stroke(); };
    m(s * .3, s * .3); m(s * .8, s * .8);
  } else {
    g.beginPath(); for (let o = -s; o < s * 2; o += s / 2) { g.moveTo(o, s); g.lineTo(o + s, 0); } g.stroke();
  }
  return c;
}
const patternCache = new Map();
function patternFor(color, kind) {
  const key = color + kind + dpr;
  if (!patternCache.has(key)) patternCache.set(key, ctx.createPattern(hatchTile(color, kind), 'repeat'));
  return patternCache.get(key);
}
let texture = null;

/* ---------- Camera ---------- */
const cam = { k: 1, cx: 0, cy: 0 }, target = { k: 1, cx: 0, cy: 0 };
let follow = true, kWorld = 1;
function boxPlanar(box) {
  let [w, s, e, n] = box; if (e < w) e += 360;
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (let i = 0; i <= 6; i++) for (let j = 0; j <= 6; j++) {
    const p = proj([w + (e - w) * i / 6, s + (n - s) * j / 6]); if (!p) continue;
    x0 = Math.min(x0, p[0]); x1 = Math.max(x1, p[0]); y0 = Math.min(y0, p[1]); y1 = Math.max(y1, p[1]);
  }
  return [x0, y0, x1, y1];
}
function fitBox(box, pad = .94) {
  const [x0, y0, x1, y1] = boxPlanar(box), bw = Math.max(1, x1 - x0), bh = Math.max(1, y1 - y0);
  const contain = Math.min(W / bw, H / bh) * pad, cover = Math.max(W / bw, H / bh) * pad;
  return { k: contain * Math.min(W > H * 1.1 ? 1.1 : 1.3, Math.sqrt(cover / contain)), cx: (x0 + x1) / 2, cy: (y0 + y1) / 2 };
}
function camBoxFor(y) {
  const col = W < H * 1.1 ? 2 : 1;
  let i = CAM.findIndex(c => c[0] >= y); if (i <= 0) return CAM[0][col]; if (i === -1) return CAM[CAM.length - 1][col];
  const ya = CAM[i - 1][0], a = CAM[i - 1][col], yb = CAM[i][0], b = CAM[i][col];
  let t = (y - ya) / (yb - ya); t = t * t * (3 - 2 * t);
  const ca = [(a[0] + a[2]) / 2, (a[1] + a[3]) / 2], cb = [(b[0] + b[2]) / 2, (b[1] + b[3]) / 2];
  const sa = [a[2] - a[0], a[3] - a[1]], sb = [b[2] - b[0], b[3] - b[1]];
  const cx = ca[0] + (cb[0] - ca[0]) * t, cy = ca[1] + (cb[1] - ca[1]) * t;
  const sx = Math.exp(Math.log(sa[0]) + (Math.log(sb[0]) - Math.log(sa[0])) * t), sy = Math.exp(Math.log(sa[1]) + (Math.log(sb[1]) - Math.log(sa[1])) * t);
  return [cx - sx / 2, cy - sy / 2, cx + sx / 2, cy + sy / 2];
}
const screenX = px => W / 2 + (px - cam.cx) * cam.k, screenY = py => H / 2 + (py - cam.cy) * cam.k;

/* ---------- Data ---------- */
let year = 117, playing = false, selected = null, userPicked = false;
let windows = [], peopleIdx = [], RELATIONS = {}, REALMS = {};
const winCache = new Map(), peopleCache = new Map();
let cur = null, prev = null, fadeStart = 0, wanted = '';
const FADE = 380;
// Composites never painted as one realm from afar: colonial empires (their members carry clearer names, such as British Raj
// or French Africa) and modern unions where one color would mislead.
const NO_UNIFY = new Set(['(British Empire)', '(Spanish Empire)', '(Portuguese Empire)', '(Netherlands)', '(Dutch Republic)', '(Batavian Republic)',
  '(French First Republic)', '(French Directory)', '(French Consulate)', '(First French Empire)', '(Bourbon Kingdom of France)', '(French Second Republic)',
  '(Second French Empire)', '(French Third Republic)', '(Vichy France)', '(French Fourth Republic)', '(Russian Federation)', '(Commonwealth of Nations)',
  '(July Monarchy)', '(Kingdom of Holland)']);

const getJSON = url => fetch(url).then(r => { if (!r.ok) throw new Error(`${url}: ${r.status}`); return r.json(); });
// A few shapes in the border data come wound the wrong way round; on the sphere such a ring encloses
// the whole world but its own outline, so a click anywhere would land in it. Turn those rings back.
function fixWinding(f) {
  const g = f.geometry, polys = !g ? [] : g.type === 'Polygon' ? [g.coordinates] : g.type === 'MultiPolygon' ? g.coordinates : [];
  for (const p of polys) if (d3.geoArea({ type: 'Polygon', coordinates: p }) > 2 * Math.PI) for (const ring of p) ring.reverse();
}
function prepFeature(f) {
  fixWinding(f);
  const p = f.properties, lp = proj(p.l) || [0, 0], bb = boxPlanar(p.b);
  return { id: p.i, n: p.n, k: p.k, f: p.f, t: p.t, m: p.m ? p.m.split(';').map(s => s.trim()).filter(Boolean) : [], o: p.o || null,
    a: p.a, lx: lp[0], ly: lp[1], bw: bb[2] - bb[0], bh: bb[3] - bb[1], box: p.b, geo: f, path: null };
}
const pathOf = f => f.path || (f.path = toPath(f.geo));
function windowIndexFor(y) { let lo = 0, hi = windows.length - 1; while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (windows[mid][0] <= y) lo = mid; else hi = mid - 1; } return lo; }
function loadWindow(i) {
  if (!winCache.has(i)) winCache.set(i, getJSON(DATA + windows[i][2]).then(t => {
    const feats = topojson.feature(t, t.objects.s).features.map(prepFeature);
    // shapes that share a border in the plate are neighbors (the snapshot lists those in force in its year)
    try { topojson.neighbors(t.objects.s.geometries).forEach((nb, j) => { feats[j].nb = nb.map(k => feats[k]); }); } catch (e) { feats.forEach(f => { f.nb = []; }); }
    return feats;
  }));
  return winCache.get(i);
}
function peopleIndexFor(y) { let k = 0; for (let j = 0; j < peopleIdx.length; j++) if (peopleIdx[j][0] <= y) k = j; return k; }
function loadPeople(i) {
  if (!peopleCache.has(i)) peopleCache.set(i, getJSON(DATA + peopleIdx[i][1]).then(t => {
    const feats = topojson.feature(t, t.objects.p).features.map(f => { const x = prepFeature(f); x.n = NAME_FIX[x.n] || x.n; return x; });
    const all = new Path2D(); for (const f of feats) all.addPath(pathOf(f));
    return { i, feats, all };
  }));
  return peopleCache.get(i);
}
function relationsAt(y) {
  const vassal = new Map(), union = new Map();
  for (const [name, r] of Object.entries(RELATIONS)) {
    if (!r.y.some(([a, b]) => a <= y && y <= b)) continue;
    if (r.k === 'v') vassal.set(r.a, r.b);
    else if (r.k === 'u') { union.set(r.a, r.b); union.set(r.b, r.a); }
  }
  return { vassal, union };
}

// A scene is everything in force in one year: realms, composites, overlords, and peoples.
function buildScene(feats, people, y) {
  const act = feats.filter(f => f.f <= y && y <= f.t);
  const comps = new Map();
  for (const f of act) if (f.k === 'c' && !NO_UNIFY.has(f.n) && (!comps.has(f.n) || comps.get(f.n).a < f.a)) comps.set(f.n, f);
  const { vassal, union } = relationsAt(y);
  const plain = act.filter(f => f.k === 'p').sort((a, b) => b.a - a.a);
  for (const f of plain) {
    f.cs = f.m.filter(n => comps.has(n)).map(n => comps.get(n)).sort((a, b) => b.a - a.a);
    f.ov = f.o || vassal.get(f.n) || null;
    f.un = union.get(f.n) || null;
  }
  // a composite nested inside a larger active composite
  for (const c of comps.values()) c.parent = null;
  for (const f of plain) for (let i = 1; i < f.cs.length; i++) if (!f.cs[i].parent && f.cs[i] !== f.cs[0]) f.cs[i].parent = f.cs[0];
  const key = act.map(f => f.id).sort((a, b) => a - b).join(',') + '|' + (people ? people.i : '');
  return { y, key, plain, comps, people, cache: new Map() };
}

// Which composites are seen up close (members shown on their own) at the current zoom.
function revealSet(S) {
  // a composite shows its members when its home is large on screen, or, zoomed in, when its home lies off screen
  // (New York in 1667 then reads as the English colonies, not as a nameless part of England);
  // small leagues of city-states (Sumer, the Mycenaean palaces) open sooner, at half the width
  const lim = .6 * Math.min(W, H), out = new Set(), local = zoomLvl() > 1;
  for (const c of S.comps.values()) {
    if (c.bw * cam.k > (c.a < 150000 ? lim / 2 : lim)) { out.add(c.n); continue; }
    if (local) { const x = screenX(c.lx), y = screenY(c.ly); if (x < 0 || x > W || y < 0 || y > H) out.add(c.n); }
  }
  return out;
}
// How every realm is painted for a given set of revealed composites.
function paintPlan(S, rev) {
  const rk = [...rev].sort().join(';');
  if (S.cache.has(rk)) return S.cache.get(rk);
  const fills = new Map(), unified = new Map(), hatch = new Map(), borders = new Path2D(), inner = new Path2D();
  const add = (m, key, path) => { if (!m.has(key)) m.set(key, new Path2D()); m.get(key).addPath(path); };
  const outlines = [], seenOut = new Set(), labels = [];
  for (const f of S.plain) {
    const path = pathOf(f);
    const top = f.cs.find(c => !rev.has(c.n));
    if (top) {
      add(unified, colorFor(bare(top.n)), path); inner.addPath(path);
      if (!seenOut.has(top.n)) { seenOut.add(top.n); outlines.push({ c: top, open: false }); }
    } else {
      if (f.ov) add(hatch, colorFor(bare(f.ov)), path);
      else add(fills, colorFor(f.n), path);
      borders.addPath(path);
      for (const c of f.cs) if (!seenOut.has(c.n)) { seenOut.add(c.n); outlines.push({ c, open: true }); }
    }
  }
  // labels: unified composites and realms shown on their own, largest first, one per name
  const seen = new Set();
  for (const o of outlines) if (!o.open && !seen.has(o.c.n)) { seen.add(o.c.n); labels.push({ n: bare(o.c.n), s: true, color: colorFor(bare(o.c.n)), lx: o.c.lx, ly: o.c.ly, bw: o.c.bw, bh: o.c.bh, a: o.c.a }); }
  for (const f of S.plain) {
    if (f.cs.some(c => !rev.has(c.n)) || seen.has(f.n)) continue;
    seen.add(f.n);
    const elector = f.cs.some(c => c.n === '(Holy Roman Empire)') && /^(Electorate of|Electoral Palatinate$|Brandenburg-Prussia$|Kingdom of Bohemia$|Archbishopric of (Mainz|Trier|Cologne))/.test(f.n);
    labels.push({ n: f.n, s: true, color: colorFor(f.ov ? bare(f.ov) : f.n), lx: f.lx, ly: f.ly, bw: f.bw, bh: f.bh, a: f.a, crown: elector, minor: /minor states$/i.test(f.n) });
  }
  if (S.people) for (const f of S.people.feats) labels.push({ n: f.n, s: false, lx: f.lx, ly: f.ly, bw: f.bw, bh: f.bh, a: f.a });
  labels.sort((a, b) => b.a - a.a);
  const plan = {
    fills: [...fills].map(([c, path]) => ({ c, path, fill: rgba(c, .17), band: rgba(c, .55) })),
    unified: [...unified].map(([c, path]) => ({ c, path, fill: rgba(c, .19) })),
    hatch: [...hatch].map(([c, path]) => ({ c, path, band: rgba(c, .35) })),
    outlines, borders, inner, labels
  };
  S.cache.set(rk, plan);
  return plan;
}

function setSceneFor(y) {
  if (!windows.length) return;
  const wi = windowIndexFor(y), pi = peopleIdx.length ? peopleIndexFor(y) : -1;
  const want = `${wi}|${pi}|${y}`; wanted = want;
  Promise.all([loadWindow(wi), pi >= 0 ? loadPeople(pi) : null]).then(([feats, people]) => {
    if (wanted !== want) return;
    const S = buildScene(feats, people, y);
    if (cur && cur.key === S.key) { cur.y = y; return; }
    prev = cur; cur = S; fadeStart = performance.now(); updatePanel(); kick();
    [wi - 1, wi + 1].forEach(j => { if (j >= 0 && j < windows.length) loadWindow(j).catch(() => {}); });
  }).catch(err => { console.error(err); });
}

/* ---------- Drawing ---------- */
function drawPolitics(S, alpha, k) {
  if (!S || alpha <= 0) return;
  const plan = paintPlan(S, revealSet(S));
  ctx.globalAlpha = alpha;
  const band = Math.max(2.4, Math.min(7, 2.4 * Math.sqrt(k / kWorld))) / k;
  for (const g of plan.unified) { ctx.fillStyle = g.fill; ctx.fill(g.path); }
  for (const g of plan.fills) {
    ctx.fillStyle = g.fill; ctx.fill(g.path);
    ctx.save(); ctx.clip(g.path); ctx.lineWidth = band * 2; ctx.strokeStyle = g.band; ctx.stroke(g.path); ctx.restore();
  }
  for (const g of plan.hatch) {
    const pat = patternFor(rgba(g.c, .55), 'hatch'); pat.setTransform(new DOMMatrix().scale(1 / (k * dpr)));
    ctx.fillStyle = pat; ctx.fill(g.path);
    ctx.save(); ctx.clip(g.path); ctx.lineWidth = band * 1.4; ctx.strokeStyle = g.band; ctx.stroke(g.path); ctx.restore();
  }
  // members of a composite seen from afar: faint inner lines, then one band around the whole
  ctx.lineWidth = .6 / k; ctx.strokeStyle = C.inner; ctx.stroke(plan.inner);
  for (const o of plan.outlines) {
    const col = colorFor(bare(o.c.n)), path = pathOf(o.c);
    if (!o.open) { ctx.save(); ctx.clip(path); ctx.lineWidth = band * 2; ctx.strokeStyle = rgba(col, .6); ctx.stroke(path); ctx.restore(); }
  }
  if (S.people) { ctx.setLineDash([1 / k, 2.2 / k]); ctx.lineWidth = .7 / k; ctx.strokeStyle = C.people; ctx.stroke(S.people.all); }
  ctx.setLineDash([5 / k, 1.6 / k, 1.2 / k, 1.6 / k]); ctx.lineWidth = .9 / k; ctx.strokeStyle = C.border; ctx.stroke(plan.borders);
  // a composite seen up close keeps a broad outline in its own color
  ctx.setLineDash([]);
  for (const o of plan.outlines) if (o.open) {
    const col = colorFor(bare(o.c.n)), path = pathOf(o.c);
    ctx.lineWidth = band * 1.5; ctx.strokeStyle = rgba(col, .28); ctx.stroke(path);
    ctx.lineWidth = 1.6 / k; ctx.strokeStyle = shade(col, .3); ctx.stroke(path);
  }
  ctx.setLineDash([]); ctx.globalAlpha = 1;
}

const labelRects = [];
const hit = (r) => { for (const q of labelRects) if (r[0] < q[2] && r[2] > q[0] && r[1] < q[3] && r[3] > q[1]) return true; return false; };
function spaced(text, em) {
  if (hasLS) { ctx.letterSpacing = em ? `${em}px` : '0px'; return text; }
  return em ? text.split('').join(' ') : text;
}
function drawCrown(x, y, s, color) {
  ctx.save(); ctx.translate(x, y); ctx.beginPath();
  ctx.moveTo(-s, s * .45); ctx.lineTo(-s, -s * .25); ctx.lineTo(-s * .5, s * .1); ctx.lineTo(0, -s * .55); ctx.lineTo(s * .5, s * .1); ctx.lineTo(s, -s * .25); ctx.lineTo(s, s * .45); ctx.closePath();
  ctx.fillStyle = color; ctx.strokeStyle = C.halo; ctx.lineWidth = 2; ctx.stroke(); ctx.fill(); ctx.restore();
}
function drawText(lines, x, y, fs, font, color, em, alpha = 1, nudge = false, crown = false) {
  ctx.font = font(fs); ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  const lh = fs * 1.05, shown = lines.map(l => spaced(l, em));
  const ws = shown.map(s => ctx.measureText(s).width), w = Math.max(...ws), h = lh * lines.length;
  const cw = crown ? fs * 1.1 : 0;
  if (nudge && x > 0 && x < W) { const lo = (w + cw) / 2 + 6, hi = W - (w + cw) / 2 - 6; const nx = Math.min(hi, Math.max(lo, x)); if (Math.abs(nx - x) < w * .4) x = nx; }
  const r = [x - (w + cw) / 2 - 2, y - h / 2 - 1, x + (w + cw) / 2 + 2, y + h / 2 + 1];
  if (r[0] < 3 || r[2] > W - 3 || r[1] < 3 || r[3] > H - 3 || hit(r)) { if (hasLS) ctx.letterSpacing = '0px'; return false; }
  labelRects.push(r);
  const tx = x + cw / 2;
  ctx.globalAlpha = alpha; ctx.lineJoin = 'round'; ctx.lineWidth = Math.max(2.5, fs * .22); ctx.strokeStyle = C.halo; ctx.fillStyle = color;
  shown.forEach((s, i) => { const yy = y - h / 2 + lh * (i + .5); ctx.strokeText(s, tx, yy); ctx.fillText(s, tx, yy); });
  if (hasLS) ctx.letterSpacing = '0px';
  if (crown) drawCrown(tx - w / 2 - fs * .6, y - h / 2 + lh * .5, fs * .38, color);
  ctx.globalAlpha = 1;
  return true;
}
function splitTwo(name) {
  const w = name.split(' '); if (w.length < 2) return [name];
  let best = 1, bd = Infinity;
  for (let i = 1; i < w.length; i++) { const a = w.slice(0, i).join(' ').length, b = w.slice(i).join(' ').length; if (Math.abs(a - b) < bd) { bd = Math.abs(a - b); best = i; } }
  return [w.slice(0, best).join(' '), w.slice(best).join(' ')];
}
const FONT_SC = fs => `${fs}px 'IM Fell English SC', 'Palatino Linotype', Palatino, Georgia, serif`;
const FONT_IT = fs => `italic ${fs}px 'IM Fell English', 'Palatino Linotype', Palatino, Georgia, serif`;
function drawLabels(S) {
  labelRects.length = 0;
  const wr = wrap.getBoundingClientRect();
  const reserve = [...overlays, ...markerEls.values()]; if (flagEl && !flagEl.hidden) reserve.push(flagEl);
  for (const el of reserve) { if (el.hidden) continue; const q = el.getBoundingClientRect(); labelRects.push([q.left - wr.left - 4, q.top - wr.top - 4, q.right - wr.left + 4, q.bottom - wr.top + 4]); }
  const zoom = cam.k / kWorld;
  // cities (dots first so labels avoid them)
  const cityRank = zoom > 8 ? 4 : zoom > 4.5 ? 3 : zoom > 2.2 ? 2 : 1, cityLbl = [];
  for (const c of CITIES) {
    if (year < c[3] || year > c[4] || c[5] > cityRank) continue;
    const p = proj([c[1], c[2]]); if (!p) continue;
    const x = screenX(p[0]), y = screenY(p[1]); if (x < -20 || x > W + 20 || y < -20 || y > H + 20) continue;
    const r = c[5] === 1 ? 3.4 : c[5] === 4 ? 2.1 : 2.6;
    ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2); ctx.fillStyle = '#f3ead4'; ctx.fill(); ctx.lineWidth = 1.3; ctx.strokeStyle = C.city; ctx.stroke();
    if (c[5] === 1) { ctx.beginPath(); ctx.arc(x, y, 1.2, 0, Math.PI * 2); ctx.fillStyle = C.city; ctx.fill(); }
    labelRects.push([x - r - 1, y - r - 1, x + r + 1, y + r + 1]);
    cityLbl.push([c, x, y]);
  }
  // realms
  let n = 0;
  if (S) for (const f of paintPlan(S, revealSet(S)).labels) {
    if (n > 80) break;
    const sw = f.bw * cam.k, sh = f.bh * cam.k; if (sw < 26 || sh < 10) continue;
    const x = screenX(f.lx), y = screenY(f.ly);
    if (f.s) {
      if (f.minor && zoom < 3) continue;
      const name = f.minor ? 'Imperial minor states' : f.n.toUpperCase();
      if (f.minor) { if (drawText([name], x, y, 11, FONT_IT, shade(f.color, .45), 0, .85)) n++; continue; }
      let lines = [name], fs = Math.min(30, sw / (name.length * .78), sh * .42);
      const two = splitTwo(name);
      if (two.length === 2) { const fs2 = Math.min(30, sw / (Math.max(two[0].length, two[1].length) * .78), sh * .3); if (fs2 > fs * 1.25) { lines = two; fs = fs2; } }
      if (fs < 9) continue;
      // shrink in place before moving, and never move far, so a name stays on its own land
      let done = false;
      for (const m of [1, .8, .64, .5]) {
        if (fs * m < 9 || done) break;
        if (drawText(lines, x, y, fs * m, FONT_SC, shade(f.color, .5), fs * m * .12, 1, true, f.crown)) { n++; done = true; }
      }
      if (!done) {
        const m = Math.max(9 / fs, .5);
        for (const dy of [.6, -.6]) { if (drawText(lines, x, y + dy * fs * m * lines.length, fs * m, FONT_SC, shade(f.color, .5), fs * m * .12, 1, true, f.crown)) { n++; break; } }
      }
    } else if (zoom > 1.3 || f.a > 2e6) {
      let lines = [f.n], fs = Math.min(15, sw / (f.n.length * .55), sh * .4);
      const two = splitTwo(f.n);
      if (two.length === 2) { const fs2 = Math.min(15, sw / (Math.max(two[0].length, two[1].length) * .55), sh * .28); if (fs2 > fs * 1.2) { lines = two; fs = fs2; } }
      if (fs < 9.5) continue;
      if (drawText(lines, x, y, fs, FONT_IT, C.peopleText, 0, .9)) n++;
    }
  }
  // seas
  for (const s of SEAS) {
    if (s[3] > (zoom > 4 ? 3 : zoom > 1.8 ? 2 : 1)) continue;
    const p = proj([s[1], s[2]]); if (!p) continue;
    const fs = Math.max(10, Math.min(16, 9 + zoom * 1.2));
    const lines = [s[0].toUpperCase()]; const latin = s[4] && year >= s[5] && year <= s[6];
    if (drawText(lines, screenX(p[0]), screenY(p[1]), fs, FONT_IT, C.sea, fs * .28, .85) && latin)
      drawText([s[4]], screenX(p[0]), screenY(p[1]) + fs * 1.15, fs * .85, FONT_IT, C.sea, 0, .8);
  }
  // city names last, they give way to realm names
  for (const [c, x, y] of cityLbl) {
    const fs = c[5] === 1 ? 13 : c[5] === 4 ? 11 : 12;
    ctx.font = FONT_IT(fs); const w = ctx.measureText(c[0]).width;
    for (const [dx, al] of [[6, 'left'], [-6, 'right']]) {
      const x0 = al === 'left' ? x + dx : x + dx - w, r = [x0 - 1, y - fs * .6, x0 + w + 1, y + fs * .6];
      if (hit(r) || r[0] < 3 || r[2] > W - 3) continue;
      labelRects.push(r); ctx.textAlign = al; ctx.textBaseline = 'middle'; ctx.lineWidth = 3; ctx.strokeStyle = C.halo; ctx.fillStyle = C.city;
      ctx.strokeText(c[0], x + dx, y); ctx.fillText(c[0], x + dx, y); break;
    }
  }
}

function drawWorld(g, w, h, k, cx, cy, now) {
  const saved = ctx; ctx = g;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = C.margin; ctx.fillRect(0, 0, w, h);
  ctx.setTransform(dpr * k, 0, 0, dpr * k, dpr * (w / 2 - cx * k), dpr * (h / 2 - cy * k));
  ctx.fillStyle = C.ocean; ctx.fill(P.sphere);
  ctx.lineWidth = .6 / k; ctx.strokeStyle = C.grat; ctx.stroke(P.grat);
  // engraved water lines around every coast
  ctx.lineJoin = 'round';
  for (const [lw, a] of [[17, .1], [12, .14], [7.5, .2], [3.6, .3]]) {
    ctx.lineWidth = lw / k; ctx.strokeStyle = `rgba(${C.ripple},${a})`; ctx.stroke(P.land);
    ctx.lineWidth = (lw - 1.5) / k; ctx.strokeStyle = C.ocean; ctx.stroke(P.land);
  }
  ctx.fillStyle = C.land; ctx.fill(P.land);
  const mp = patternFor('rgba(141,108,72,.38)', 'mount'); mp.setTransform(new DOMMatrix().scale(1 / (k * dpr)));
  ctx.fillStyle = 'rgba(141,108,72,.06)'; ctx.fill(P.mount); ctx.fillStyle = mp; ctx.fill(P.mount);
  const t = Math.min(1, (now - fadeStart) / FADE);
  if (prev && t < 1) drawPolitics(prev, 1 - t, k);
  drawPolitics(cur, prev && t < 1 ? t : 1, k);
  ctx.fillStyle = C.lake; ctx.fill(P.lakes); ctx.lineWidth = .6 / k; ctx.strokeStyle = 'rgba(58,92,98,.6)'; ctx.stroke(P.lakes);
  const zoom = k / kWorld;
  ctx.strokeStyle = C.river; ctx.lineCap = 'round';
  ctx.lineWidth = 1.5 / k; ctx.stroke(P.riv1);
  if (zoom > 1.4) { ctx.lineWidth = 1 / k; ctx.stroke(P.riv2); }
  if (zoom > 3) { ctx.lineWidth = .7 / k; ctx.stroke(P.riv3); }
  ctx.lineWidth = 1 / k; ctx.strokeStyle = C.coast; ctx.stroke(P.land);
  ctx.lineWidth = 1.4 / k; ctx.stroke(P.sphere);
  ctx = saved;
  return t < 1;
}

// The engraved base and the realms are drawn once into a larger offscreen plate, then moved and scaled each frame.
const plate = { cv: document.createElement('canvas'), k: 0, cx: 0, cy: 0, w: 0, h: 0, key: '' };
function plateFits(key) {
  if (plate.key !== key || !plate.k) return false;
  const r = cam.k / plate.k; if (r < .9 || r > 1.12) return false;
  const vx0 = cam.cx - W / 2 / cam.k, vx1 = cam.cx + W / 2 / cam.k, vy0 = cam.cy - H / 2 / cam.k, vy1 = cam.cy + H / 2 / cam.k;
  const px0 = plate.cx - plate.w / 2 / plate.k, px1 = plate.cx + plate.w / 2 / plate.k, py0 = plate.cy - plate.h / 2 / plate.k, py1 = plate.cy + plate.h / 2 / plate.k;
  return vx0 >= px0 && vx1 <= px1 && vy0 >= py0 && vy1 <= py1;
}
function render(now) {
  if (!P.land) return false;
  const fading = prev && now - fadeStart < FADE;
  let busy = false;
  if (fading) busy = drawWorld(ctx, W, H, cam.k, cam.cx, cam.cy, now);
  else {
    const key = cur ? cur.key + '#' + [...revealSet(cur)].sort().join(';') : 'none';
    if (!plateFits(key)) {
      plate.w = Math.round(W * 1.5); plate.h = Math.round(H * 1.5); plate.k = cam.k; plate.cx = cam.cx; plate.cy = cam.cy; plate.key = key;
      plate.cv.width = Math.round(plate.w * dpr); plate.cv.height = Math.round(plate.h * dpr);
      drawWorld(plate.cv.getContext('2d'), plate.w, plate.h, plate.k, plate.cx, plate.cy, now);
    }
    const s = cam.k / plate.k;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.fillStyle = C.margin; ctx.fillRect(0, 0, W, H);
    ctx.setTransform(dpr * s, 0, 0, dpr * s, dpr * (W / 2 + (plate.cx - cam.cx) * cam.k - plate.w / 2 * s), dpr * (H / 2 + (plate.cy - cam.cy) * cam.k - plate.h / 2 * s));
    ctx.imageSmoothingQuality = 'high'; ctx.drawImage(plate.cv, 0, 0, plate.w, plate.h);
  }
  // paper, vignette, labels in screen space
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.globalCompositeOperation = 'multiply'; ctx.fillStyle = texture; ctx.fillRect(0, 0, W, H);
  const vg = ctx.createRadialGradient(W / 2, H / 2, Math.min(W, H) * .35, W / 2, H / 2, Math.hypot(W, H) * .62);
  vg.addColorStop(0, 'rgba(255,255,255,0)'); vg.addColorStop(1, 'rgba(150,115,70,.32)'); ctx.fillStyle = vg; ctx.fillRect(0, 0, W, H);
  ctx.globalCompositeOperation = 'source-over';
  placeMarkers();
  drawLabels(cur);
  return busy;
}

/* ---------- Markers ---------- */
const markersEl = $('#markers'), markerEls = new Map(); let flagEl = null;
const persist = y => y < -1000 ? 150 : y < 0 ? 50 : y < 1500 ? 25 : y < 1800 ? 12 : 4;
// zoomed out the chronicle shows the turning points of world history; zoomed in, the history of what is in view
const zoomLvl = () => { const z = cam.k / kWorld; return z < 1.7 ? 1 : z < 3.6 ? 2 : 3; };
function inView(e, pad = 0) {
  const p = proj(e.ll); if (!p) return false;
  const x = screenX(p[0]), y = screenY(p[1]); return x >= -pad && x <= W + pad && y >= -pad && y <= H + pad;
}
const shown = e => e.lvl <= zoomLvl() && inView(e);
const MAX_MARKERS = 9;
const liveEvents = () => EVENTS.filter(e => year >= e.y && year - e.y <= persist(e.y) && shown(e))
  .sort((a, b) => a.lvl - b.lvl || b.y - a.y).slice(0, MAX_MARKERS).sort((a, b) => a.y - b.y || a.id - b.id);
function placeMarkers() {
  const live = new Set(liveEvents().map(e => e.id));
  if (selected && !live.has(selected.id) && !playing) live.add(selected.id);
  for (const [id, el] of markerEls) if (!live.has(id)) { el.remove(); markerEls.delete(id); }
  for (const id of live) {
    const e = EVENTS[id]; let el = markerEls.get(id);
    if (!el) {
      el = document.createElement('button'); el.className = 'ev'; el.setAttribute('aria-label', `${e.d}: ${e.t}`); el.innerHTML = '<i></i>';
      el.addEventListener('click', ev => { ev.stopPropagation(); pickEvent(e, false); });
      markersEl.appendChild(el); markerEls.set(id, el);
    }
    const p = proj(e.ll); const x = screenX(p[0]), y = screenY(p[1]);
    el.hidden = x < 0 || x > W || y < 0 || y > H;
    el.style.transform = `translate(${x}px, ${y}px)`; el.classList.toggle('on', selected && selected.id === id);
  }
  if (selected && markerEls.has(selected.id) && !markerEls.get(selected.id).hidden) {
    if (!flagEl) { flagEl = document.createElement('div'); flagEl.className = 'flag'; markersEl.appendChild(flagEl); }
    const p = proj(selected.ll); let x = screenX(p[0]), y = screenY(p[1]);
    flagEl.textContent = selected.t; flagEl.hidden = false;
    const fw = flagEl.offsetWidth; const flip = x + 14 + fw > W - 8;
    flagEl.style.transform = flip ? `translate(${x - 14 - fw}px, ${y}px) translateY(-50%)` : `translate(${x + 14}px, ${y}px) translateY(-50%)`;
  } else if (flagEl) flagEl.hidden = true;
}

/* ---------- Animation loop ---------- */
let raf = 0, last = 0;
function kick() { if (!raf) raf = requestAnimationFrame(frame); }
function frame(now) {
  raf = 0; const dt = Math.min(64, now - (last || now)); last = now;
  let busy = false;
  if (playing) {
    const sp = year < -1000 ? 90 : year < 0 ? 50 : year < 1500 ? 34 : 16;
    setYear(year + sp * dt / 1000, true); busy = true;
    if (year >= END) { playing = false; setPlayIcon(); }
  }
  if (follow) Object.assign(target, fitBox(camBoxFor(year)));
  const a = reduceMotion ? 1 : 1 - Math.exp(-dt / 170);
  const lk = Math.log(cam.k), tk = Math.log(target.k);
  if (Math.abs(lk - tk) > 1e-4 || Math.abs(cam.cx - target.cx) * cam.k > .3 || Math.abs(cam.cy - target.cy) * cam.k > .3) {
    cam.k = Math.exp(lk + (tk - lk) * a); cam.cx += (target.cx - cam.cx) * a; cam.cy += (target.cy - cam.cy) * a; busy = true; updatePanelThrottled();
  }
  syncZoom();
  if (render(now)) busy = true;
  if (busy) kick(); else last = 0;
}

/* ---------- Zoom / pan ---------- */
const zoomer = d3.zoom().clickDistance(5).on('zoom', ev => {
  if (!ev.sourceEvent) return;
  const t = ev.transform; cam.k = t.k; cam.cx = (W / 2 - t.x) / t.k; cam.cy = (H / 2 - t.y) / t.k;
  Object.assign(target, cam); setFollow(false); $('#tip').hidden = true; updatePanelThrottled(); kick();
});
d3.select(canvas).call(zoomer);
function syncZoom() { canvas.__zoom = d3.zoomIdentity.translate(W / 2 - cam.cx * cam.k, H / 2 - cam.cy * cam.k).scale(cam.k); }
function setFollow(on) { follow = on; $('#follow').setAttribute('aria-pressed', String(on)); if (on) kick(); }
$('#follow').addEventListener('click', () => setFollow(!follow));
$('#zin').addEventListener('click', () => { setFollow(false); target.k = Math.min(kWorld * 40, target.k * 1.7); kick(); });
$('#zout').addEventListener('click', () => { setFollow(false); target.k = Math.max(kWorld * .8, target.k / 1.7); kick(); });

const fmtArea = a => a >= 1e6 ? `About ${(a / 1e6).toFixed(a >= 1e7 ? 0 : 1)} million sq. km` : a >= 1e4 ? `About ${Math.round(a / 1e3).toLocaleString()} thousand sq. km` : `About ${Math.round(a / 100) * 100 || a} sq. km`;
function realmSpan(n) { const r = REALMS[n]; return r ? `${fmtSpan(r.f)} to ${r.t >= 2024 ? 'today' : fmtSpan(r.t)}` : ''; }
const hitCtx = document.createElement('canvas').getContext('2d');
canvas.addEventListener('click', ev => {
  const tip = $('#tip'); if (!cur) return;
  const r = canvas.getBoundingClientRect(), sx = ev.clientX - r.left, sy = ev.clientY - r.top;
  const px = (sx - W / 2) / cam.k + cam.cx, py = (sy - H / 2) / cam.k + cam.cy;
  let found = null;
  for (let i = cur.plain.length - 1; i >= 0; i--) { const f = cur.plain[i]; if (hitCtx.isPointInPath(pathOf(f), px, py)) { found = f; break; } }
  let people = null;
  if (!found && cur.people) for (const f of cur.people.feats) if (hitCtx.isPointInPath(pathOf(f), px, py)) { people = f; break; }
  if (!found && !people) { tip.hidden = true; return; }
  tip.innerHTML = '';
  const line = (tag, text) => { const el = document.createElement(tag); el.textContent = text; tip.appendChild(el); };
  if (found) {
    line('b', found.n);
    const span = realmSpan(found.n); if (span) line('span', span);
    const ruler = rulerAt(found.n); if (ruler) line('span', `Ruled by ${ruler}`);
    const capital = capitalAt(found.n); if (capital) line('span', `Capital: ${capital}`);
    const pop = fmtPop(popAt(found.n)); if (pop) line('span', `Population: ${pop}`);
    const fsT = cur.plain.filter(f => f.n === found.n), who = notablesAt(found.n, fsT).slice(0, 3).map(p => p[0]);
    if (who.length) line('span', `Notable: ${andList(who)}`);
    const top = found.cs.find(c => bare(c.n) !== found.n); if (top) line('span', `Part of the ${bare(top.n)}`);
    if (found.ov) line('span', `Under ${found.ov}`);
    openSnapshot(found.n, { people: false });
  } else {
    line('b', people.n); line('span', 'Peoples without a state');
    const who = notablesAt(people.n, cur.people.feats.filter(f => f.n === people.n)).slice(0, 3).map(p => p[0]);
    if (who.length) line('span', `Notable: ${andList(who)}`);
    openSnapshot(people.n, { people: true });
  }
  const more = document.createElement('button'); more.type = 'button'; more.className = 'tip-more'; more.textContent = 'Full snapshot below';
  more.addEventListener('click', e => { e.stopPropagation(); tip.hidden = true; snapEl.scrollIntoView({ behavior: reduceMotion ? 'auto' : 'smooth', block: 'start' }); });
  tip.appendChild(more);
  tip.querySelectorAll('span').forEach(s => s.style.display = 'block');
  tip.hidden = false;
  const tw = tip.offsetWidth, th = tip.offsetHeight;
  // inside the frame whatever its size: flip to the other side of the pointer before clamping
  let tx = sx + 12, ty = sy + 12;
  if (tx + tw > W - 8) tx = sx - 12 - tw; if (ty + th > H - 8) ty = sy - 12 - th;
  tip.style.left = Math.max(8, Math.min(W - tw - 8, tx)) + 'px'; tip.style.top = Math.max(8, Math.min(H - th - 8, ty)) + 'px';
});

/* ---------- Snapshot: one realm (or people) in one year ---------- */
const snapEl = $('#snapshot');
let snap = null, lastSnapKey = '', snapFly = false;
const lately = y => y < -1000 ? 150 : y < 0 ? 75 : y < 1500 ? 40 : y < 1800 ? 20 : 10;
const fmtReign = r => `${r[0]} (${r[2] >= END ? `from ${fmtSpan(r[1])}` : r[1] === r[2] ? fmtSpan(r[1]) : `${fmtSpan(r[1])} to ${fmtSpan(r[2])}`})`;
function snapFeats(S = cur) {
  if (!snap || !S) return [];
  return snap.people ? (S.people ? S.people.feats.filter(f => f.n === snap.n) : []) : S.plain.filter(f => f.n === snap.n);
}
// is a place inside one of these shapes, allowing for coastal sites a little off the simplified shore
function placeIn(fs, ll) {
  const p = proj(ll); if (!p) return false;
  for (const f of fs) if (hitCtx.isPointInPath(pathOf(f), p[0], p[1])) return true;
  for (const [dx, dy] of [[.3, 0], [-.3, 0], [0, .3], [0, -.3], [.22, .22], [-.22, .22], [.22, -.22], [-.22, -.22]]) {
    const q = proj([ll[0] + dx, ll[1] + dy]); if (!q) continue;
    for (const f of fs) if (hitCtx.isPointInPath(pathOf(f), q[0], q[1])) return true;
  }
  return false;
}
function openSnapshot(n, opt = {}) {
  snap = { n, people: !!opt.people }; snapFly = !!opt.fly; lastSnapKey = '';
  renderSnapshot(); writeHash();
}
function closeSnapshot() { snap = null; snapEl.hidden = true; lastSnapKey = ''; writeHash(); }
$('#snapClose').addEventListener('click', () => { closeSnapshot(); $('#tip').hidden = true; });
$('#snapFly').addEventListener('click', () => {
  const fs = snapFeats(); if (!fs.length) return;
  const big = fs.reduce((a, b) => (b.a > a.a ? b : a)); setFollow(false); Object.assign(target, fitBox(big.box, .8)); kick();
});
$('#snapLink').addEventListener('click', () => {
  writeHash(true);
  const b = $('#snapLink'), done = t => { b.textContent = t; setTimeout(() => { b.textContent = 'Copy link'; }, 1600); };
  if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(location.href).then(() => done('Link copied'), () => done('Copy the address bar'));
  else done('Copy the address bar');
});
function snapButton(name, people, label) {
  const b = document.createElement('button'); b.type = 'button'; b.className = 'snap-ref'; b.textContent = label || name;
  b.addEventListener('click', () => openSnapshot(name, { people, fly: true })); return b;
}
function renderSnapshot() {
  if (!snap) { snapEl.hidden = true; return; }
  const y = Math.round(year) || 1, fs = snapFeats();
  const key = `${snap.n}|${snap.people}|${y}|${cur ? cur.key : ''}|${Object.keys(REALM_INFO).length}`;
  if (key === lastSnapKey) return; lastSnapKey = key;
  snapEl.hidden = false;
  const n = snap.n, c = cardOf(n), col = colorFor(fs.length && fs[0].ov ? bare(fs[0].ov) : n);
  const sw = $('#snapSw'); sw.style.background = snap.people ? 'transparent' : col; sw.style.borderColor = snap.people ? '#9a968e' : shade(col, .3);
  sw.classList.toggle('dotted', snap.people);
  $('#snapWhen').textContent = `Snapshot · ${fmtYear(y)}`;
  $('#snapName').textContent = n;
  $('#snapSpan').textContent = snap.people ? 'Peoples without a state' : realmSpan(n);
  const desc = $('#snapDesc'); desc.textContent = c && c.x ? c.x : ''; desc.hidden = !desc.textContent;
  const dl = $('#snapFacts'); dl.innerHTML = '';
  const fact = (k, v, cls) => {
    if (v == null || v === '' || (Array.isArray(v) && !v.length)) return;
    const dt = document.createElement('dt'); dt.textContent = k; const dd = document.createElement('dd'); if (cls) dd.className = cls;
    if (Array.isArray(v)) v.forEach((x, i) => { if (i) dd.append(', '); dd.append(x); }); else if (v instanceof Node) dd.append(v); else dd.textContent = v;
    dl.append(dt, dd);
  };
  if (!fs.length) {
    const r = REALMS[n];
    const msg = document.createElement('span');
    const when = fmtYear(y) + (fmtYear(y).endsWith('.') ? '' : '.');
    msg.textContent = snap.people ? `Not drawn on the map in ${when}` : `Not on the map in ${when}`;
    fact('In this year', msg, 'muted');
    if (r && !snap.people) {
      const go = document.createElement('button'); go.type = 'button'; go.className = 'snap-ref';
      const to = y < r.f ? r.f : r.t; go.textContent = `Go to ${fmtYear(to)}`;
      go.addEventListener('click', () => { stopPlay(); snapFly = true; setYear(to); renderChron(); }); fact('Its years', go);
    }
    $('#snapFly').hidden = true; renderSnapNews([], y); return;
  }
  $('#snapFly').hidden = false;
  if (snapFly) { snapFly = false; const big = fs.reduce((a, b) => (b.a > a.a ? b : a)); setFollow(false); Object.assign(target, fitBox(big.box, .8)); kick(); }
  if (!snap.people) {
    const ruler = rulerAt(n, y);
    fact('In power', ruler || 'No ruler recorded for this year', ruler ? '' : 'muted');
    if (c && c.rulers) {
      const rs = c.rulers.slice().sort((a, b) => a[1] - b[1]);
      const prev = rs.filter(r => r[2] < y).pop(), next = rs.find(r => r[1] > y);
      if (prev) fact('Before', fmtReign(prev));
      if (next) fact('After', fmtReign(next));
    }
    fact('Capital', capitalAt(n, y));
    if (c) { fact('Government', c.gov); fact('Faith', c.faith); }
    const pop = fmtPop(popAt(n, y)); if (pop) fact('Population', pop[0].toUpperCase() + pop.slice(1) + ' (estimate)');
    notableFact(fact, n, fs, y);
    const f0 = fs[0], stand = [];
    const top = (f0.cs || []).find(c => bare(c.n) !== n);
    if (top) { const r2 = rulerAt(top.n, y); stand.push(`Part of the ${bare(top.n)}${r2 ? `, under ${r2.replace(/ \(.*?\)/g, '')}` : ''}`); }
    if (f0.ov) stand.push(`Subject to ${f0.ov}`);
    if (f0.un) stand.push(`In personal union with ${f0.un}`);
    fact('Standing', stand.join('. '));
    const vassals = [...new Set(cur.plain.filter(g => g.ov === n).map(g => g.n))].sort();
    fact('Holds as subjects', vassals.map(v => snapButton(v, false)));
    const nb = new Map();
    for (const f of fs) for (const g of (f.nb || [])) if (g.k === 'p' && g.n !== n && g.f <= y && y <= g.t) nb.set(g.n, g);
    fact('Neighbors', [...nb.values()].sort((a, b) => b.a - a.a).slice(0, 12).map(g => snapButton(g.n, false)));
    fact('Extent', fmtArea(fs.reduce((s, f) => s + f.a, 0)));
    if (y < -1000 && c && c.rulers && c.rulers.length) fact('Note', 'Reign dates this early are approximate.', 'muted');
  } else {
    notableFact(fact, n, fs, y);
    fact('Extent', fmtArea(fs.reduce((s, f) => s + f.a, 0)));
  }
  renderSnapNews(fs, y);
}
function notableFact(fact, n, fs, y) {
  const all = notablesAt(n, fs, y); if (!all.length) return;
  const box = document.createElement('div'); box.className = 'snap-ppl';
  const show = k => {
    box.innerHTML = '';
    for (const p of all.slice(0, k)) {
      const row = document.createElement('span'); row.className = 'pp';
      const nm = document.createElement('b'); nm.textContent = p[0];
      const yr = document.createElement('small'); yr.textContent = ` (${lifeOf(p)})`;
      row.append(nm, `, ${p[3]}`, yr); box.appendChild(row);
    }
    if (all.length > k) {
      const more = document.createElement('button'); more.type = 'button'; more.className = 'snap-ref';
      more.textContent = `${all.length - k} more`; more.addEventListener('click', () => show(all.length)); box.appendChild(more);
    }
  };
  show(6); fact('People of note', box);
}
function renderSnapNews(fs, y) {
  const box = $('#snapNews'); box.innerHTML = '';
  const r = snap.people ? null : REALMS[snap.n];
  const w = lately(y);
  const inside = fs.length ? e => placeIn(fs, e.ll) : () => false;
  let past = fs.length ? EVENTS.filter(e => e.y <= y && y - e.y <= w && inside(e)).sort((a, b) => b.y - a.y || a.lvl - b.lvl).slice(0, 4) : [];
  let title = 'What is going on';
  if (!past.length && fs.length) {
    const from = r ? r.f : y - 4 * w;
    past = EVENTS.filter(e => e.y <= y && e.y >= from && inside(e)).sort((a, b) => b.y - a.y).slice(0, 3);
    if (past.length) title = 'Earlier in its history';
  }
  const until = r ? Math.min(r.t, y + 3 * w) : y + 3 * w;
  const ahead = fs.length ? EVENTS.filter(e => e.y > y && e.y <= until && inside(e)).sort((a, b) => a.y - b.y || a.lvl - b.lvl)[0] : null;
  $('#snapNewsTitle').textContent = title;
  if (!past.length && !ahead) { const p = document.createElement('p'); p.className = 'muted'; p.textContent = 'Nothing recorded here in these years.'; box.appendChild(p); return; }
  for (const [e, isAhead] of [...past.map(e => [e, false]), ...(ahead ? [[ahead, true]] : [])]) {
    const b = document.createElement('button'); b.type = 'button'; b.className = 'snap-ev' + (isAhead ? ' ahead' : '');
    b.innerHTML = '<span class="dt"></span><span class="nm"></span>';
    b.querySelector('.dt').textContent = isAhead ? `Ahead · ${e.d}` : e.d; b.querySelector('.nm').textContent = e.t;
    b.addEventListener('click', () => pickEvent(e, true)); box.appendChild(b);
  }
}
// The address carries the year and the open snapshot, so every year and realm has its own link.
let hashTimer = 0;
function writeHash(now) {
  const put = () => {
    hashTimer = 0; if (playing && !now) return;
    const parts = [`y=${Math.round(year) || 1}`]; if (snap) parts.push(`${snap.people ? 'p' : 'r'}=${encodeURIComponent(snap.n)}`);
    const h = '#' + parts.join('&'); if (location.hash !== h) try { history.replaceState(null, '', h); } catch (e) {}
  };
  if (now) { clearTimeout(hashTimer); put(); return; }
  if (!hashTimer) hashTimer = setTimeout(put, 300);
}
function readHash() {
  const q = new URLSearchParams(location.hash.slice(1)); let y = parseInt(q.get('y'), 10);
  if (!isFinite(y)) y = null; else { y = Math.max(START, Math.min(END, y)); if (y === 0) y = 1; }
  const r = q.get('r'), p = q.get('p');
  return { y, n: r || p || null, people: !r && !!p };
}

/* ---------- Timeline ---------- */
const track = $('#track'), thumb = $('#thumb');
function buildTimeline() {
  const eras = $('#eras'); eras.innerHTML = '';
  const SHORT = { 'Bronze Age': 'Bronze', 'Iron Age': 'Iron', 'Classical Antiquity': 'Classical', 'Middle Ages': 'Medieval', 'Early Modern': 'Early Mod.', 'Modern Age': 'Modern' };
  for (const [a, b, name] of ERAS) {
    const d = document.createElement('div'); d.className = 'era'; d.style.left = (y2t(a) * 100) + '%'; d.style.width = ((y2t(b) - y2t(a)) * 100) + '%';
    const s = document.createElement('span'); s.innerHTML = '<span class="long"></span><span class="short"></span>';
    s.firstChild.textContent = name; s.lastChild.textContent = SHORT[name]; d.appendChild(s); d.title = name; eras.appendChild(d);
  }
  const ticks = $('#ticks'); ticks.innerHTML = '';
  for (const e of EVENTS) { const d = document.createElement('div'); d.className = 'tick'; d.style.left = (y2t(e.y) * 100) + '%'; ticks.appendChild(d); }
  requestAnimationFrame(fitEraLabels);
  const sc = $('#scale'); sc.innerHTML = '';
  for (const y of [-3000, -2000, -1000, -500, 1, 500, 1000, 1500, 2000]) {
    const s = document.createElement('span'); s.style.left = (y2t(y) * 100) + '%'; s.textContent = y < 0 ? `${-y} BC` : y === 1 ? 'AD 1' : `${y}`;
    if ([-2000, -500, 500, 1500].includes(y)) s.className = 'minor';
    if (y === -3000) s.style.transform = 'translateX(-20%)'; if (y === 2000) s.style.transform = 'translateX(-70%)'; sc.appendChild(s);
  }
}
function fitEraLabels() {
  for (const era of document.querySelectorAll('.era')) {
    const sp = era.firstElementChild, room = era.clientWidth - 6; sp.className = '';
    if (sp.offsetWidth > room) { sp.className = 'is-short'; if (sp.offsetWidth > room) sp.className = 'is-none'; }
  }
  const sc = $('#scale'); sc.classList.toggle('tight', sc.clientWidth < 760);
}
new ResizeObserver(fitEraLabels).observe(track);
if (document.fonts && document.fonts.ready) document.fonts.ready.then(fitEraLabels);
function setYear(y, fromPlay) {
  year = Math.max(START, Math.min(END, y));
  const shown = fromPlay ? snapYear(year) : Math.round(year) || 1;
  $('#yr').textContent = fmtYear(shown); $('#ageYear').textContent = fmtYear(shown); $('#auc').textContent = auc(shown);
  $('#eraName').textContent = eraOf(year);
  thumb.style.left = (y2t(year) * 100) + '%';
  track.setAttribute('aria-valuenow', String(Math.round(year))); track.setAttribute('aria-valuetext', fmtYear(shown));
  setSceneFor(fromPlay ? shown : Math.round(year) || 1);
  if (!userPicked || (selected && !(year >= selected.y && year - selected.y <= persist(selected.y)))) {
    userPicked = false; const live = liveEvents(); const nsel = live.length ? live[live.length - 1] : null;
    if (nsel !== selected) { selected = nsel; renderChron(); }
  }
  updatePanelThrottled(); writeHash(); kick();
}
let dragging = false;
function yearFromPointer(ev) { const r = track.getBoundingClientRect(); return snapYear(t2y(Math.max(0, Math.min(1, (ev.clientX - r.left) / r.width)))); }
track.addEventListener('pointerdown', ev => { dragging = true; track.setPointerCapture(ev.pointerId); stopPlay(); setYear(yearFromPointer(ev)); });
track.addEventListener('pointermove', ev => { if (dragging) setYear(yearFromPointer(ev)); });
track.addEventListener('pointerup', () => { dragging = false; renderChron(); });
const stepBack = () => { const y = Math.round(year) || 1; let n = snapYear(y - stepFor(y - 1)); if (n >= y) n = snapYear(y - 2 * stepFor(y - 1)); return n; };
const stepFwd = () => { const y = Math.round(year) || 1; let n = snapYear(y + stepFor(y)); if (n <= y) n = snapYear(y + 2 * stepFor(y)); return n; };
track.addEventListener('keydown', ev => {
  if (ev.key === 'ArrowRight' || ev.key === 'ArrowUp') { stopPlay(); setYear(ev.shiftKey ? snapYear(year + 10 * stepFor(year)) : stepFwd()); ev.preventDefault(); }
  else if (ev.key === 'ArrowLeft' || ev.key === 'ArrowDown') { stopPlay(); setYear(ev.shiftKey ? snapYear(year - 10 * stepFor(year - 1)) : stepBack()); ev.preventDefault(); }
  else if (ev.key === ' ') { togglePlay(); ev.preventDefault(); }
});
$('#back').addEventListener('click', () => { stopPlay(); setYear(stepBack()); renderChron(); });
$('#fwd').addEventListener('click', () => { stopPlay(); setYear(stepFwd()); renderChron(); });
function setPlayIcon() { $('#playIcon').innerHTML = playing ? '<path d="M4 2.5h3v11H4zM9 2.5h3v11H9z"/>' : '<path d="M4 2.5v11l9-5.5z"/>'; $('#play').setAttribute('aria-label', playing ? 'Pause' : 'Play'); }
function stopPlay() { if (playing) { playing = false; setPlayIcon(); writeHash(); } }
function togglePlay() { playing = !playing; if (playing) { if (year >= END) setYear(START); userPicked = false; setFollow(true); } else writeHash(); setPlayIcon(); kick(); }
$('#play').addEventListener('click', togglePlay);
$('#fromStart').addEventListener('click', () => { setYear(START); userPicked = false; playing = true; setFollow(true); setPlayIcon(); kick(); });

/* ---------- Panel ---------- */
function pickEvent(e, fly) {
  stopPlay(); selected = e; userPicked = true; setYear(e.y);
  if (fly) {
    const base = fitBox(camBoxFor(e.y)), p = proj(e.ll);
    setFollow(false); target.k = Math.max(base.k * 1.9, target.k); target.cx = p[0]; target.cy = p[1];
  }
  renderChron(); kick();
}
const chronWindow = y => y < -1000 ? 500 : y < 0 ? 250 : y < 1500 ? 150 : y < 1800 ? 60 : 30;
let lastChronKey = '';
function chronList() {
  const win = chronWindow(year);
  if (selected && !userPicked && !shown(selected)) { const live = liveEvents(); selected = live.length ? live[live.length - 1] : null; }
  const pool = EVENTS.filter(e => Math.abs(e.y - year) <= win * 3 && shown(e));
  const past = pool.filter(e => e.y <= year && year - e.y <= win).sort((a, b) => b.y - a.y || a.lvl - b.lvl).slice(0, 5);
  if (selected && selected.y <= year && !past.includes(selected)) { past.unshift(selected); past.length = Math.min(past.length, 5); }
  const ahead = pool.filter(e => e.y > year).sort((a, b) => a.y - b.y || a.lvl - b.lvl)[0];
  const list = past.map(e => [e, false]); if (ahead) list.push([ahead, true]);
  return list;
}
function renderChron(force) {
  const list = chronList();
  const key = list.map(([e]) => e.id).join(',') + '|' + (selected ? selected.id : '') + '|' + zoomLvl();
  if (!force && key === lastChronKey) return; lastChronKey = key;
  const scope = $('#chronScope'); if (scope) scope.textContent = zoomLvl() === 1 ? 'The world' : 'In view';
  const el = $('#chron'); el.innerHTML = '';
  if (!list.length) { el.textContent = 'Nothing recorded here in these years. Zoom out or move the map.'; return; }
  const open = selected && list.some(([e]) => e === selected) ? selected : list[0][1] ? null : list[0][0];
  for (const [e, isAhead] of list) {
    const on = selected && selected.id === e.id;
    const card = document.createElement('article'); card.className = 'entry' + (on ? ' on' : '') + (isAhead ? ' ahead' : '');
    const hd = document.createElement('button'); hd.className = 'hd'; hd.addEventListener('click', () => pickEvent(e, true));
    hd.innerHTML = `<div class="dt"></div><div class="nm"></div>`;
    hd.querySelector('.dt').textContent = isAhead ? `Ahead · ${e.d}` : e.d; hd.querySelector('.nm').textContent = e.t;
    card.appendChild(hd);
    if (e === open) {
      const p = document.createElement('p'); p.textContent = e.x; card.appendChild(p);
      const pl = document.createElement('div'); pl.className = 'pl'; pl.textContent = e.p; card.appendChild(pl);
    }
    el.appendChild(card);
  }
}
let panelTimer = 0;
function updatePanelThrottled() { if (!panelTimer) panelTimer = setTimeout(() => { panelTimer = 0; updatePanel(); }, 120); }
let lastRealmKey = '';
function viewBounds() {
  // the lon/lat box on screen, sampled along the edges of the map
  let x0 = 180, y0 = 90, x1 = -180, y1 = -90;
  for (let i = 0; i <= 8; i++) for (const [sx, sy] of [[i / 8 * W, 0], [i / 8 * W, H], [0, i / 8 * H], [W, i / 8 * H], [i / 8 * W, H / 2], [W / 2, i / 8 * H]]) {
    const ll = proj.invert([(sx - W / 2) / cam.k + cam.cx, (sy - H / 2) / cam.k + cam.cy]);
    if (!ll || !isFinite(ll[0]) || !isFinite(ll[1])) continue;
    x0 = Math.min(x0, ll[0]); x1 = Math.max(x1, ll[0]); y0 = Math.min(y0, ll[1]); y1 = Math.max(y1, ll[1]);
  }
  return x0 < x1 ? [x0, y0, x1, y1] : [-180, -90, 180, 90];
}
function updatePanel() {
  if (!cur) return;
  renderChron();
  renderSnapshot();
  // the great realms of the age (zoomed out) or of the land in view (zoomed in); a composite counts as one realm
  const local = zoomLvl() > 1, vb = viewBounds(), rev = revealSet(cur);
  const seen = new Map();
  for (const f of cur.plain) {
    const top = f.cs.find(c => !rev.has(c.n));
    const ent = top ? { n: bare(top.n), a: top.a, box: top.box } : { n: f.n, a: f.a, box: f.box };
    if (/minor states|tribes|peoples/i.test(ent.n)) continue;
    let w = ent.a;
    if (local) {
      // measure each piece by its own share of the view, and add up the pieces of a composite
      const b = f.box, ix = Math.min(b[2], vb[2]) - Math.max(b[0], vb[0]), iy = Math.min(b[3], vb[3]) - Math.max(b[1], vb[1]);
      if (ix <= 0 || iy <= 0) continue;
      w = f.a * (ix * iy) / Math.max(1e-6, (b[2] - b[0]) * (b[3] - b[1]));
      if (seen.has(ent.n)) { seen.get(ent.n).w += w; continue; }
    }
    if (!seen.has(ent.n) || seen.get(ent.n).w < w) seen.set(ent.n, { ...ent, w });
  }
  const realms = [...seen.values()].sort((a, b) => b.w - a.w).slice(0, local ? 9 : 7);
  $('#realmsTitle').textContent = local ? 'Realms in View' : 'The Great Realms';
  const key = realms.map(r => r.n).join('|') + Math.round(year); if (key === lastRealmKey) return; lastRealmKey = key;
  const ul = $('#realms'); ul.innerHTML = '';
  for (const f of realms) {
    const li = document.createElement('li'), b = document.createElement('button'), col = colorFor(f.n);
    b.innerHTML = '<span class="sw"></span><span class="rn"><span></span><small></small></span>';
    b.firstChild.style.background = col; b.firstChild.style.borderColor = shade(col, .3);
    b.querySelector('.rn > span').textContent = f.n;
    const who = rulerAt(f.n.startsWith('(') ? f.n : (REALM_INFO[`(${f.n})`] ? `(${f.n})` : f.n));
    b.querySelector('small').textContent = who;
    b.addEventListener('click', () => { setFollow(false); Object.assign(target, fitBox(f.box, .8)); openSnapshot(f.n, { people: false }); kick(); });
    li.appendChild(b); ul.appendChild(li);
  }
}
const cardOf = n => REALM_INFO[n] || REALM_INFO[bare(n)] || REALM_INFO[`(${n})`];
function rulerAt(n, y = Math.round(year) || 1) {
  const c = cardOf(n); if (!c || !c.rulers) return '';
  const now = c.rulers.filter(r => r[1] <= y && y <= r[2]).sort((a, b) => a[1] - b[1]);
  if (!now.length) return '';
  const fmt = r => `${r[0]} (${r[2] >= END ? `from ${fmtSpan(r[1])}` : r[1] === r[2] ? fmtSpan(r[1]) : `${fmtSpan(r[1])} to ${fmtSpan(r[2])}`})`;
  if (y >= END) {
    // the last year: a reign that runs to the end may have ended within it, so keep the latest holder of each office
    const office = r => {
      const m = r[0].match(/\(([^()]*)\)[^()]*$/), role = (m ? m[1].toLowerCase() : '').split(/\bthen\b/).pop().replace(/^[\s,]+|[\s,]+$/g, '');
      return /prime minister|chief adviser|premier|chancellor/.test(role) ? 'pm' : /president/.test(role) ? 'pres' : /^rama |^[ivxl]+$/.test(role) ? '' : role;
    };
    const at = new Map(c.rulers.map((r, i) => [r, i])), by = new Map();
    for (const r of now) { const k = office(r), o = by.get(k); if (!o || r[1] > o[1] || (r[1] === o[1] && at.get(r) > at.get(o))) by.set(k, r); }
    const keep = [...by.values()].sort((a, b) => a[1] - b[1]);
    if (keep.length === 1 && keep[0][1] === y) {
      const before = now.filter(r => r !== keep[0] && r[1] < y && office(r) === office(keep[0])).sort((a, b) => b[1] - a[1])[0];
      if (before) return `${before[0]} (${fmtSpan(before[1])} to ${fmtSpan(y)}), then ${fmt(keep[0])}`;
    }
    return keep.slice(0, 2).map(fmt).join(' and ');
  }
  // a year in which one reign ended and the next began reads as a succession, not a joint rule
  const last = now[now.length - 1];
  const succ = now.length > 1 && y < END && last[1] === y && now.slice(0, -1).every(r => r[2] === y && r[1] < y);
  if (succ) return now.slice(-2).map(fmt).join(', then ');
  return now.slice(0, 2).map(fmt).join(' and ');
}
function capitalAt(n, y = Math.round(year) || 1) {
  const c = cardOf(n); if (!c || !c.cap) return '';
  const now = c.cap.filter(r => r[1] <= y && y <= r[2]); return now.map(r => r[0]).join(' and ');
}
// Population: dated estimates per realm, [[year, people], ...], read geometrically between them.
// The first estimate reaches back three years and the last forward thirty; a 0 ends the series,
// holding the estimate before it until that year (a realm whose extent then collapsed).
const popOf = n => POP[n] || POP[bare(n)] || POP[`(${n})`];
function popAt(n, y = Math.round(year) || 1) {
  const p = popOf(n); if (!p || !p.length) return 0;
  const first = p[0], last = p[p.length - 1];
  if (y < first[0]) return first[0] - y <= 3 ? first[1] : 0;
  if (y >= last[0]) return !last[1] || y - last[0] > 30 ? 0 : last[1];
  for (let i = 1; i < p.length; i++) if (y < p[i][0]) {
    const [y0, v0] = p[i - 1], [y1, v1] = p[i];
    return v1 ? v0 * Math.pow(v1 / v0, (y - y0) / (y1 - y0)) : v0;
  }
  return 0;
}
function fmtPop(v) {
  if (!v) return '';
  if (v >= 1e9) return `about ${+(v / 1e9).toFixed(2)} billion`;
  if (v >= 1e6) { const m = v / 1e6; return `about ${m >= 10 ? Math.round(m) : +m.toFixed(1)} million`; }
  const k = Math.pow(10, Math.floor(Math.log10(v)) - 1);
  return `about ${(Math.round(v / k) * k).toLocaleString('en-US')}`;
}
// People of note: [name, from, to, role, lon, lat, rank, active]. Rank 1 is known to the whole world.
// A life (active = 0) counts from the age of twenty-five; an active span (1) counts whole.
// They belong to whatever realm holds the place where they did their work in that year.
function notablesAt(n, fs, y = Math.round(year) || 1) {
  if (!PEOPLE.length || !fs.length) return [];
  // whoever holds power that year already heads the card, so leave them out here
  const c = cardOf(n), heads = c && c.rulers ? c.rulers.filter(r => r[1] <= y && y <= r[2]).map(r => r[0]) : [];
  const out = [], inAny = ll => { const q = proj(ll); if (!q) return false;
    for (const f of cur.plain) if (hitCtx.isPointInPath(pathOf(f), q[0], q[1])) return true;
    if (cur.people) for (const f of cur.people.feats) if (hitCtx.isPointInPath(pathOf(f), q[0], q[1])) return true;
    return false; };
  for (const p of PEOPLE) {
    if (y > p[2] || y < (p[7] ? p[1] : p[1] + 25)) continue;
    if (heads.some(h => h === p[0] || h.startsWith(p[0] + ' ('))) continue;
    const ll = [p[4], p[5]], q = proj(ll); if (!q) continue;
    // a place inside a realm belongs to it alone; the allowance for coastal sites only applies
    // to a place that falls in no realm at all on the simplified shores
    if (fs.some(f => hitCtx.isPointInPath(pathOf(f), q[0], q[1])) || (placeIn(fs, ll) && !inAny(ll))) out.push(p);
  }
  return out.sort((a, b) => a[6] - b[6] || a[1] - b[1]);
}
const lifeOf = p => `${p[7] ? 'active ' : ''}${p[1] === p[2] ? fmtSpan(p[1]) : `${fmtSpan(p[1])} to ${p[2] >= END ? 'today' : fmtSpan(p[2])}`}`;
const andList = a => a.length < 3 ? a.join(' and ') : `${a.slice(0, -1).join(', ')}, and ${a[a.length - 1]}`;

/* ---------- Resize & boot ---------- */
function resize() {
  const r = wrap.getBoundingClientRect(); W = Math.max(1, r.width); H = Math.max(1, r.height);
  dpr = Math.min(2, window.devicePixelRatio || 1); canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr);
  patternCache.clear(); texture = makeTexture(); plate.key = '';
  kWorld = fitBox([-180, -60, 180, 82], .98).k;
  zoomer.scaleExtent([kWorld * .8, kWorld * 40]);
  if (follow) Object.assign(target, fitBox(camBoxFor(year)));
  kick();
}
new ResizeObserver(resize).observe(wrap);

async function loadInfo() {
  try {
    const [ev, realms, cities] = await Promise.all(['events.json', 'realms.json', 'cities.json'].map(f => getJSON(INFO + f)));
    REALM_INFO = realms;
    // people of note and population estimates are extras: the cards stand without them
    const [ppl, pop] = await Promise.all(['people.json', 'population.json'].map(f => getJSON(INFO + f).catch(e => { console.error(e); return null; })));
    if (ppl) PEOPLE = ppl; if (pop) POP = pop;
    const have = new Set(EVENTS.map(e => e.y + '|' + e.t));
    for (const e of ev) if (!have.has(e.y + '|' + e.t)) EVENTS.push(e);
    EVENTS.sort((a, b) => a.y - b.y || a.lvl - b.lvl); EVENTS.forEach((e, i) => e.id = i);
    for (const c of cities) CITIES.push(c);
    lastRealmKey = ''; renderChron(true); updatePanel(); plate.key = ''; kick();
  } catch (err) { console.error(err); }
}
const hash0 = readHash();
window.addEventListener('hashchange', () => {
  const h = readHash(); if (h.y == null) return;
  stopPlay(); setYear(h.y); renderChron();
  if (h.n) openSnapshot(h.n, { people: h.people, fly: true }); else if (snap) closeSnapshot();
});
async function boot() {
  buildTimeline();
  try {
    const [win, ppl, rel, realms, base] = await Promise.all(['windows.json', 'peoples.json', 'relations.json', 'realms.json', 'base.json'].map(f => getJSON(DATA + f)));
    windows = win; peopleIdx = ppl; RELATIONS = rel; REALMS = realms;
    const land = topojson.feature(base, base.objects.land);
    P.land = toPath(land); P.lakes = toPath(topojson.feature(base, base.objects.lakes)); P.mount = toPath(topojson.feature(base, base.objects.mountains));
    const rv = topojson.feature(base, base.objects.rivers).features;
    P.riv1 = toPath({ type: 'FeatureCollection', features: rv.filter(f => f.properties.r <= 2) });
    P.riv2 = toPath({ type: 'FeatureCollection', features: rv.filter(f => f.properties.r > 2 && f.properties.r <= 4) });
    P.riv3 = toPath({ type: 'FeatureCollection', features: rv.filter(f => f.properties.r > 4) });
    P.sphere = toPath({ type: 'Sphere' }); P.grat = toPath(d3.geoGraticule10());
    resize(); Object.assign(cam, target);
    if (hash0.y != null) year = hash0.y;
    if (follow) Object.assign(target, fitBox(camBoxFor(year))); Object.assign(cam, target);
    const wi = windowIndexFor(year), pi = peopleIndexFor(year);
    const [feats, people] = await Promise.all([loadWindow(wi), loadPeople(pi)]);
    cur = buildScene(feats, people, year);
    if (document.fonts && document.fonts.load) await Promise.race([Promise.all([document.fonts.load(FONT_SC(20)), document.fonts.load(FONT_IT(20))]), new Promise(r => setTimeout(r, 2500))]);
    $('#loading').hidden = true;
    const y0 = hash0.y != null ? hash0.y : 117;
    selected = EVENTS.find(e => e.y === y0) || null; setYear(y0); renderChron(true); updatePanel(); kick();
    if (hash0.n) openSnapshot(hash0.n, { people: hash0.people, fly: true });
    loadInfo();
  } catch (err) {
    console.error(err);
    $('#loading').textContent = 'The map data did not load. Reload the page to try again.';
  }
}
window.__atlas = { setYear: y => { stopPlay(); setYear(y); renderChron(); }, scene: () => cur, view: box => { setFollow(false); Object.assign(target, fitBox(box, .95)); kick(); }, follow: () => setFollow(true) };
boot();
})();
