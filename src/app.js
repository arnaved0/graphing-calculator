{
'use strict';
const E = window.GEngine, MQ = MathQuill.getInterface(2);
E.cas = window.GCAS || null;
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const COLORS = ['#c74440', '#2d70b3', '#388c46', '#6042a6', '#000000', '#fa7e19'];
const SWATCHES = ['#c74440', '#2d70b3', '#388c46', '#fa7e19', '#6042a6', '#000000'];
const isArr = Array.isArray;

/* ======================= state ======================= */
let uid = 1, colorIdx = 0;
const state = {
  rows: [], mode: '2d', title: 'Untitled Graph', edit: false,
  view: { cx: 0, cy: 0, kx: 0, ky: 0 },
  set: { grid: true, minor: true, nums: true, xaxis: true, yaxis: true, xlabel: '', ylabel: '', xstep: '', ystep: '', arrows: false, polar: false, deg: false, projector: false, reverse: false, complex: true, quality: 'high' },
  s3: { perspective: 0.35, axes: true, grid: true, nums: true, labels: true, box: true, mesh: false, gridType: 'cartesian', bounds: null },
};
const V = state.view;
const nextColor = () => COLORS[colorIdx++ % COLORS.length];
const STYLE = () => ({ hidden: false, lines: true, ls: 'solid', lw: 2.5, lop: 1, op: 0.4, points: true, ps: 'point', psz: 9, label: false, ltext: '', cview: 'domain', showIm: false });
function newExpr(latex = '', extra = {}) { return { id: uid++, type: 'expr', latex, color: nextColor(), ...STYLE(), smin: -10, smax: 10, sstep: '', tmin: null, tmax: null, vfmt: 'dec', ...extra }; }
function newNote(text = '') { return { id: uid++, type: 'note', text }; }
const colStyle = () => ({ color: nextColor(), hidden: false, ps: 'point', psz: 9, lines: false, points: true, ls: 'solid', lw: 2.5 });
function newTable(cols) { return { id: uid++, type: 'table', cols: cols || [{ latex: 'x_1', cells: [], ...colStyle() }, { latex: 'y_1', cells: [], ...colStyle() }] }; }
let results = new Map(), items = [], selectedId = null;

/* ======================= analysis ======================= */
function engineRows() {
  return state.rows.map(r => r.type === 'table' ? { id: r.id, type: 'table', cols: r.cols.map(c => ({ latex: c.latex, cells: c.cells })) } : r.type === 'note' ? { id: r.id, type: 'note' } : { id: r.id, type: 'expr', latex: r.latex, base: r.base, tmin: r.tmin, tmax: r.tmax, umin: r.umin, umax: r.umax, vmin: r.vmin, vmax: r.vmax });
}
function analyze() {
  E.ANG = state.set.deg ? Math.PI / 180 : 1;
  const out = E.analyze(engineRows(), { mode: state.mode, complex: state.set.complex });
  results = out.results; items = out.items;
  const byId = new Map(state.rows.map(r => [r.id, r]));
  for (const it of items) it.row = byId.get(it.id);
}

/* ======================= 2D canvas ======================= */
const cv = $('#cv'), ctx = cv.getContext('2d'), gwrap = $('#gwrap'), g3wrap = $('#g3');
let W = 1, H = 1, dpr = 1, g3 = null;
const sx = x => W / 2 + (x - V.cx) * V.kx, sy = y => H / 2 - (y - V.cy) * V.ky;
const mx = px => V.cx + (px - W / 2) / V.kx, my = py => V.cy - (py - H / 2) / V.ky;
const CL = v => v > 1e6 ? 1e6 : v < -1e6 ? -1e6 : v;
const defaultK = () => Math.max(W, 1) / 20;
const PAL = () => state.set.reverse ? { bg: '#000', ink: '#fff', minor: 'rgba(255,255,255,0.10)', major: 'rgba(255,255,255,0.25)', axis: 'rgba(255,255,255,0.9)', halo: '#000' } : { bg: '#fff', ink: '#000', minor: 'rgba(0,0,0,0.06)', major: 'rgba(0,0,0,0.17)', axis: 'rgba(0,0,0,0.9)', halo: '#fff' };
function resize() {
  const r = gwrap.getBoundingClientRect(); dpr = window.devicePixelRatio || 1;
  W = Math.max(1, r.width); H = Math.max(1, r.height);
  cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
  if (!V.kx) { V.kx = V.ky = defaultK(); }
  requestDraw();
}
new ResizeObserver(resize).observe(gwrap);
let drawPending = false;
function requestDraw() { if (!drawPending) { drawPending = true; requestAnimationFrame(() => { drawPending = false; state.mode === '3d' ? draw3D() : draw(); }); } }
const isDefaultView = () => Math.abs(V.cx) < 1e-9 && Math.abs(V.cy) < 1e-9 && Math.abs(V.kx / defaultK() - 1) < 1e-6 && Math.abs(V.ky / V.kx - 1) < 1e-9;

function steps(k, override) {
  const o = parseFloat(override); if (o > 0 && k * o > 6) return { major: o, minor: o / 5 };
  const raw = (state.set.projector ? 110 : 85) / k, p = Math.pow(10, Math.floor(Math.log10(raw)));
  for (const m of [1, 2, 5, 10]) if (m * p >= raw * 0.999) return { major: m * p, minor: m * p / (m === 2 ? 4 : 5) };
  return { major: 10 * p, minor: 2 * p };
}
function labelParts(v, major) {
  const a = Math.abs(v);
  if (a < major * 1e-6) return { t: '0' };
  if (a >= 1e6 || a < 1e-4) { const e = Math.floor(Math.log10(a) + 1e-9); const m = +(v / Math.pow(10, e)).toPrecision(6); return { t: (m === 1 ? '' : m === -1 ? '-' : String(m) + '×') + '10', sup: String(e) }; }
  const d = Math.max(0, -Math.floor(Math.log10(major) + 1e-9));
  return { t: Number(v.toFixed(d)).toString() };
}
const FS = () => state.set.projector ? 16 : 12;
function drawLabel(lp, x, y, align, base) {
  const fs = FS(), P = PAL();
  ctx.font = `${fs}px Arial`; const w1 = ctx.measureText(lp.t).width;
  ctx.font = `${fs - 3}px Arial`; const w2 = lp.sup ? ctx.measureText(lp.sup).width : 0;
  const tw = w1 + w2; const x0 = align === 'center' ? x - tw / 2 : align === 'right' ? x - tw : x;
  ctx.textAlign = 'left'; ctx.textBaseline = base; ctx.lineWidth = 4; ctx.lineJoin = 'round'; ctx.strokeStyle = P.halo; ctx.fillStyle = P.ink;
  ctx.font = `${fs}px Arial`; ctx.strokeText(lp.t, x0, y); ctx.fillText(lp.t, x0, y);
  if (lp.sup) { ctx.font = `${fs - 3}px Arial`; const yy = base === 'top' ? y - 3 : y - 7; ctx.strokeText(lp.sup, x0 + w1, yy); ctx.fillText(lp.sup, x0 + w1, yy); }
}
function drawGrid() {
  const st = state.set, P = PAL(), X = steps(V.kx, st.xstep), Y = steps(V.ky, st.ystep);
  const x0 = mx(0), x1 = mx(W), y0 = my(H), y1 = my(0);
  const AX = sx(0), AY = sy(0);
  ctx.lineWidth = 1;
  if (st.grid && !st.polar) {
    const lines = (sxp, syp, col) => {
      ctx.strokeStyle = col; ctx.beginPath();
      for (let k = Math.ceil(x0 / sxp); k * sxp <= x1; k++) { const p = Math.round(sx(k * sxp)) + .5; ctx.moveTo(p, 0); ctx.lineTo(p, H); }
      for (let k = Math.ceil(y0 / syp); k * syp <= y1; k++) { const p = Math.round(sy(k * syp)) + .5; ctx.moveTo(0, p); ctx.lineTo(W, p); }
      ctx.stroke();
    };
    if (st.minor) lines(X.minor, Y.minor, P.minor);
    lines(X.major, Y.major, P.major);
  }
  if (st.grid && st.polar) {
    const rmax = Math.max(...[[0, 0], [W, 0], [0, H], [W, H]].map(([a, b]) => Math.hypot(mx(a), my(b))));
    const ring = (step, col) => { ctx.strokeStyle = col; ctx.beginPath(); for (let r = step; r <= rmax; r += step) { ctx.moveTo(AX + r * V.kx, AY); ctx.ellipse(AX, AY, r * V.kx, r * V.ky, 0, 0, Math.PI * 2); } ctx.stroke(); };
    if (st.minor) ring(X.minor, P.minor);
    ring(X.major, P.major);
    ctx.strokeStyle = P.major; ctx.beginPath();
    const R = Math.hypot(W, H) * 2;
    for (let k = 0; k < 24; k++) { const a = k * Math.PI / 12; if (k % 6 === 0) continue; ctx.moveTo(AX, AY); ctx.lineTo(AX + R * Math.cos(a), AY - R * Math.sin(a)); }
    ctx.stroke();
  }
  ctx.strokeStyle = P.axis; ctx.fillStyle = P.axis; ctx.lineWidth = state.set.projector ? 2.5 : 1.5; ctx.beginPath();
  if (st.yaxis && AX >= 0 && AX <= W) { ctx.moveTo(Math.round(AX) + .5, st.arrows ? 8 : 0); ctx.lineTo(Math.round(AX) + .5, H); }
  if (st.xaxis && AY >= 0 && AY <= H) { ctx.moveTo(0, Math.round(AY) + .5); ctx.lineTo(W - (st.arrows ? 8 : 0), Math.round(AY) + .5); }
  ctx.stroke();
  if (st.arrows) {
    if (st.yaxis && AX >= 0 && AX <= W) { ctx.beginPath(); ctx.moveTo(AX + .5, 0); ctx.lineTo(AX - 5, 10); ctx.lineTo(AX + 6, 10); ctx.fill(); }
    if (st.xaxis && AY >= 0 && AY <= H) { ctx.beginPath(); ctx.moveTo(W, AY + .5); ctx.lineTo(W - 10, AY - 5); ctx.lineTo(W - 10, AY + 6); ctx.fill(); }
  }
  if (st.nums) {
    if (st.xaxis) {
      let ly = AY + 4, base = 'top'; if (AY < 0) ly = 4; else if (AY > H - 22) { ly = H - 4; base = 'bottom'; }
      for (let k = Math.ceil(x0 / X.major); k * X.major <= x1; k++) { if (k === 0) continue; const v = k * X.major, p = sx(v); if (p < 14 || p > W - 14) continue; drawLabel(labelParts(v, X.major), p, ly, 'center', base); }
    }
    if (st.yaxis) {
      let lx = AX - 6, al = 'right'; if (AX < 44) { lx = 6; al = 'left'; } else if (AX > W) { lx = W - 56; al = 'right'; }
      for (let k = Math.ceil(y0 / Y.major); k * Y.major <= y1; k++) { if (k === 0) continue; const v = k * Y.major, p = sy(v); if (p < 10 || p > H - 10) continue; drawLabel(labelParts(v, Y.major), lx, p, al, 'middle'); }
    }
    if (st.xaxis && st.yaxis && AX >= 0 && AX <= W && AY >= 0 && AY <= H) drawLabel({ t: '0' }, AX - 6, AY + 4, 'right', 'top');
  }
  ctx.font = `italic ${FS() + 4}px "Times New Roman"`; ctx.fillStyle = P.ink; ctx.strokeStyle = P.halo; ctx.lineWidth = 4;
  if (st.xlabel && st.xaxis) { ctx.textAlign = 'right'; ctx.textBaseline = 'bottom'; const y = Math.min(H - 6, Math.max(20, AY - 6)); ctx.strokeText(st.xlabel, W - 60, y); ctx.fillText(st.xlabel, W - 60, y); }
  if (st.ylabel && st.yaxis) { ctx.textAlign = 'left'; ctx.textBaseline = 'top'; const x = Math.min(W - 80, Math.max(6, AX + 8)); ctx.strokeText(st.ylabel, x, 8); ctx.fillText(st.ylabel, x, 8); }
}

/* ---------- sampling ---------- */
// drop points that lie within a fraction of a pixel of the line through their neighbours: the canvas
// strokes far fewer vertices and the curve looks the same
function simplify(p, tol = 0.3) {
  // Douglas–Peucker: every dropped point stays within tol pixels of the drawn line
  const n = p.length / 2; if (n < 4) return p;
  const keep = new Uint8Array(n); keep[0] = keep[n - 1] = 1;
  const stack = [0, n - 1];
  while (stack.length) {
    const j = stack.pop(), i = stack.pop(); if (j - i < 2) continue;
    const ax = p[2 * i], ay = p[2 * i + 1], dx = p[2 * j] - ax, dy = p[2 * j + 1] - ay, L = Math.hypot(dx, dy);
    let best = -1, bd = tol;
    for (let k = i + 1; k < j; k++) {
      const x = p[2 * k], y = p[2 * k + 1];
      if (!(isFinite(x) && isFinite(y))) { best = k; break; }
      const d = L < 1e-9 ? Math.hypot(x - ax, y - ay) : Math.abs((x - ax) * dy - (y - ay) * dx) / L;
      if (d > bd) { bd = d; best = k; }
    }
    if (best >= 0) { keep[best] = 1; stack.push(i, best, best, j); }
  }
  const out = []; for (let k = 0; k < n; k++) if (keep[k]) out.push(p[2 * k], p[2 * k + 1]);
  return out;
}
const HQ = () => state.set.quality !== 'fast';
const simp = p => HQ() ? simplify(p, 0.08) : simplify(p, 0.35);
const toScreenXY = p => { for (let i = 0; i < p.length; i += 2) { p[i] = sx(p[i]); p[i + 1] = CL(sy(p[i + 1])); } return simp(p); };
function sampleExplicit(f, u0, u1, n, k, join, lo = -Infinity, hi = Infinity) {
  const out = []; let cur = null, pu = NaN, pv = NaN;
  const du = (u1 - u0) / n;
  const finish = () => { if (cur && cur.length >= 2) out.push(cur); cur = null; };
  for (let i = 0; i <= n; i++) {
    const u = u0 + i * du, v = f(u);
    if (!Number.isFinite(v)) {
      if (cur && Number.isFinite(pv)) { let a = pu, b = u, fa = pv; for (let j = 0; j < 30; j++) { const m = (a + b) / 2, fm = f(m); if (Number.isFinite(fm)) { a = m; fa = fm; } else b = m; } cur.push(a, fa); }
      finish(); pu = u; pv = v; continue;
    }
    if (!cur) {
      cur = [];
      if (i > 0 && !Number.isFinite(pv)) { let a = pu, b = u, fb = v; for (let j = 0; j < 30; j++) { const m = (a + b) / 2, fm = f(m); if (Number.isFinite(fm)) { b = m; fb = fm; } else a = m; } cur.push(b, fb); }
    } else if (Math.abs(v - pv) * k > 4 && !((v > hi && pv > hi) || (v < lo && pv < lo))) {
      let a = pu, b = u, fa = pv, fb = v, brk = false;
      for (let j = 0; j < 26; j++) { const m = (a + b) / 2, fm = f(m); if (!Number.isFinite(fm)) { brk = true; break; } if (Math.abs(fm - fa) > Math.abs(fb - fm)) { b = m; fb = fm; } else { a = m; fa = fm; } }
      if (brk || Math.abs(fb - fa) * k > 2) { cur.push(a, fa); if (join && !brk && Math.abs(fa) < 1e6 && Math.abs(fb) < 1e6) cur.push(b, fb); else { finish(); cur = [b, fb]; } }
    }
    cur.push(u, v); pu = u; pv = v;
  }
  finish();
  return out;
}
function sampleCurve(fx, fy, t0, t1, n) {
  const out = []; let cur = [], px = NaN, py = NaN;
  for (let i = 0; i <= n; i++) {
    const t = t0 + (t1 - t0) * i / n, x = fx(t), y = fy(t);
    if (!Number.isFinite(x) || !Number.isFinite(y)) { if (cur.length >= 4) out.push(cur); cur = []; continue; }
    if (cur.length && Math.hypot(sx(x) - sx(px), sy(y) - sy(py)) > Math.max(W, H)) { out.push(cur); cur = []; }
    cur.push(x, y); px = x; py = y;
  }
  if (cur.length >= 4) out.push(cur);
  return out;
}
// join marching-squares segments into polylines so the canvas strokes a few long paths, not thousands
function chainSegs(segs) {
  const n = segs.length / 4, q = v => Math.round(v * 8), key = (x, y) => q(x) * 1e6 + q(y);
  const ends = new Map(), used = new Uint8Array(n);
  const addEnd = (k, i) => { const a = ends.get(k); if (a) a.push(i); else ends.set(k, [i]); };
  for (let i = 0; i < n; i++) { addEnd(key(segs[4 * i], segs[4 * i + 1]), i); addEnd(key(segs[4 * i + 2], segs[4 * i + 3]), i); }
  const next = (x, y) => { const a = ends.get(key(x, y)); if (!a) return -1; for (const i of a) if (!used[i]) return i; return -1; };
  const out = [];
  for (let s0 = 0; s0 < n; s0++) {
    if (used[s0]) continue; used[s0] = 1;
    const fwd = [segs[4 * s0], segs[4 * s0 + 1], segs[4 * s0 + 2], segs[4 * s0 + 3]];
    for (let dir = 0; dir < 2; dir++) {
      const line = dir ? [] : fwd; let x = dir ? fwd[0] : fwd[fwd.length - 2], y = dir ? fwd[1] : fwd[fwd.length - 1];
      for (;;) {
        const i = next(x, y); if (i < 0) break; used[i] = 1;
        const ax = segs[4 * i], ay = segs[4 * i + 1], bx = segs[4 * i + 2], by = segs[4 * i + 3];
        const same = q(ax) === q(x) && q(ay) === q(y); x = same ? bx : ax; y = same ? by : ay; line.push(x, y);
      }
      if (dir) { const back = []; for (let k = line.length - 2; k >= 0; k -= 2) back.push(line[k], line[k + 1]); fwd.unshift(...back); }
    }
    out.push(fwd);
  }
  return out;
}
function marching(g, cell) {
  const cols = Math.ceil(W / cell) + 1, rws = Math.ceil(H / cell) + 1, vals = new Float64Array(cols * rws);
  for (let j = 0; j < rws; j++) { const y = my(j * cell); for (let i = 0; i < cols; i++) vals[j * cols + i] = g(mx(i * cell), y); }
  const segs = [], lerp = (a, b) => a / (a - b);
  for (let j = 0; j < rws - 1; j++) for (let i = 0; i < cols - 1; i++) {
    const a = vals[j * cols + i], b = vals[j * cols + i + 1], c = vals[(j + 1) * cols + i + 1], d = vals[(j + 1) * cols + i];
    if (!(isFinite(a) && isFinite(b) && isFinite(c) && isFinite(d))) continue;
    const idx = (a > 0 ? 8 : 0) | (b > 0 ? 4 : 0) | (c > 0 ? 2 : 0) | (d > 0 ? 1 : 0);
    if (idx === 0 || idx === 15) continue;
    const X = i * cell, Y = j * cell, ctr = g(mx(X + cell / 2), my(Y + cell / 2));
    const mxa = Math.max(Math.abs(a), Math.abs(b), Math.abs(c), Math.abs(d));
    if (!isFinite(ctr) || Math.abs(ctr) > mxa * 1.5) continue;
    const T = [X + cell * lerp(a, b), Y], R = [X + cell, Y + cell * lerp(b, c)], B = [X + cell * lerp(d, c), Y + cell], L = [X, Y + cell * lerp(a, d)];
    const add = (p, q) => segs.push(p[0], p[1], q[0], q[1]);
    switch (idx) {
      case 1: case 14: add(L, B); break; case 2: case 13: add(B, R); break; case 3: case 12: add(L, R); break;
      case 4: case 11: add(T, R); break; case 6: case 9: add(T, B); break; case 7: case 8: add(L, T); break;
      case 5: if (ctr > 0) { add(L, T); add(B, R); } else { add(L, B); add(T, R); } break;
      case 10: if (ctr > 0) { add(L, B); add(T, R); } else { add(L, T); add(B, R); } break;
    }
  }
  return segs;
}

/* ---------- styles ---------- */
function styleOf(it) {
  if (it.type === 'tablecol') { const c = it.row.cols[it.col]; return { color: c.color, hidden: c.hidden, ls: c.ls, lw: c.lw, ps: c.ps, psz: c.psz, lines: c.lines, points: c.points !== false, op: 0.4, lop: 1 }; }
  return it.row;
}
const visible = it => it.row && !styleOf(it).hidden;
function hexA(hex, a) { const n = parseInt(hex.slice(1), 16); return `rgba(${n >> 16 & 255},${n >> 8 & 255},${n & 255},${a})`; }
function dashFor(ls, lw) { return ls === 'dashed' ? [lw * 3.6, lw * 2.8] : ls === 'dotted' ? [0.1, lw * 2.4] : []; }
function hsl2rgb(h, s, l) { const a = s * Math.min(l, 1 - l), f = n => { const k = (n + h * 12) % 12; return l - a * Math.max(-1, Math.min(k - 3, 9 - k, 1)); }; return [f(0) * 255, f(8) * 255, f(4) * 255]; }

/* ---------- draw ---------- */
let trace = null, pois = [], hoverPoi = null, pinnedPoi = null;
const off = document.createElement('canvas'), offc = off.getContext('2d');
let lastInteract = 0, sharpTimer = null;
const interacting = () => performance.now() - lastInteract < 160;
function noteInteract() { lastInteract = performance.now(); clearTimeout(sharpTimer); sharpTimer = setTimeout(() => { if (state.mode === '3d' || items.some(i => (i.type === 'domain' || i.type === 'implicit' || i.type === 'ineq') && visible(i))) requestDraw(); }, 180); }
// Domain colouring is drawn from a per-item image cache: a coarse image right away (sized so it takes
// ~20 ms), then a sharp one built in small time slices while the page stays responsive.
function domainPixels(it, mode, cell, cv, j0, j1) {
  const w = cv.width, h = cv.height, c2 = cv.getContext('2d'), img = c2.createImageData(w, j1 - j0), d = img.data;
  for (let j = j0; j < j1; j++) {
    const im = my((j + .5) * cell);
    for (let i = 0; i < w; i++) {
      const re = mx((i + .5) * cell), v = it.f(re, im);
      const vr = typeof v === 'number' ? v : E.isC(v) ? v.re : NaN, vi = typeof v === 'number' ? 0 : E.isC(v) ? v.im : NaN;
      const k = ((j - j0) * w + i) * 4; if (!isFinite(vr) || !isFinite(vi)) { d[k + 3] = 0; continue; }
      let r, g, b;
      if (mode === 'domain' || mode === 'phase') {
        let h0 = Math.atan2(vi, vr) / (2 * Math.PI); if (h0 < 0) h0 += 1;
        let l = 0.5; if (mode === 'domain') { const lm = Math.log2(Math.hypot(vr, vi) || 1e-300); l = 0.42 + 0.16 * (lm - Math.floor(lm)); }
        const a = 0.85 * Math.min(l, 1 - l), f = n => { const kk = (n + h0 * 12) % 12; return 255 * (l - a * Math.max(-1, Math.min(kk - 3, 9 - kk, 1))); };
        r = f(0); g = f(8); b = f(4);
      } else if (mode === 'modulus') { const m = Math.hypot(vr, vi), lm = Math.log2(m || 1e-300); r = g = b = 70 + 150 * (lm - Math.floor(lm)) + (m < 1 ? 0 : 20); }
      else { const val = mode === 'real' ? vr : vi, t = Math.tanh(val / 3), lines = Math.abs(val - Math.round(val)) < 0.04 ? 0.6 : 1; if (t >= 0) { r = 255 * lines; g = b = 255 * (1 - t) * lines; } else { r = g = 255 * (1 + t) * lines; b = 255 * lines; } }
      d[k] = r; d[k + 1] = g; d[k + 2] = b; d[k + 3] = 235;
    }
  }
  c2.putImageData(img, 0, j0);
}
function drawDomain(it) {
  const mode = it.row.cview || 'domain';
  if (mode === 'grid') return drawGridMap(it);
  const key = `${V.cx},${V.cy},${V.kx},${V.ky},${W},${H},${mode},${state.set.quality}`;
  let dc = it._dom;
  if (!dc || dc.key !== key) {
    // coarse pass: pick the cell size from the measured cost per evaluation
    const per = it._evalMs || 0.002, cell = Math.max(3, Math.min(14, Math.ceil(Math.sqrt(W * H * per / 18))));
    const cv = document.createElement('canvas'); cv.width = Math.ceil(W / cell); cv.height = Math.ceil(H / cell);
    const t0 = performance.now(); domainPixels(it, mode, cell, cv, 0, cv.height);
    it._evalMs = Math.max(1e-4, (performance.now() - t0) / (cv.width * cv.height));
    dc = it._dom = { key, cell, cv };
  }
  ctx.imageSmoothingEnabled = true; ctx.drawImage(dc.cv, 0, 0, dc.cv.width * dc.cell, dc.cv.height * dc.cell);
  const goal = HQ() ? 1 : 2;
  if (dc.cell > goal && !dc.refining && !interacting()) refineDomain(it, dc, mode, goal);
}
function refineDomain(it, dc, mode, goal = 2) {
  const cell = dc.cell > 4 ? Math.max(goal, Math.ceil(dc.cell / 2.5)) : goal, cv = document.createElement('canvas');
  cv.width = Math.ceil(W / cell); cv.height = Math.ceil(H / cell); dc.refining = true;
  let j = 0;
  const step = () => {
    if (it._dom !== dc || !items.includes(it) || interacting()) { dc.refining = false; return; }
    const t0 = performance.now();
    while (j < cv.height && performance.now() - t0 < 12) { const j1 = Math.min(cv.height, j + 4); domainPixels(it, mode, cell, cv, j, j1); j = j1; }
    if (j < cv.height) { setTimeout(step, 0); return; }
    it._dom = { key: dc.key, cell, cv }; requestDraw();
  };
  setTimeout(step, 30);
}
function drawGridMap(it) {
  // image of the z-plane grid under f: each grid line is sampled adaptively; jumps (branch cuts, poles) break the line
  const st = steps(V.kx), step = st.major / 2, x0 = mx(0), x1 = mx(W), y0 = my(H), y1 = my(0);
  const fast = interacting();
  const toS = w => { const re = typeof w === 'number' ? w : E.isC(w) ? w.re : NaN, im = typeof w === 'number' ? 0 : E.isC(w) ? w.im : NaN; if (!isFinite(re) || !isFinite(im)) return null; const X = sx(re), Y = sy(im); return Math.abs(X) > 1e5 || Math.abs(Y) > 1e5 ? null : [X, Y]; };
  const line = (fx, a, b, color) => {
    ctx.strokeStyle = color; ctx.beginPath();
    const N = fast ? 80 : 160, maxDepth = fast ? 5 : 11; let pen = false;
    const emit = (p) => { if (!p) { pen = false; return; } if (pen) ctx.lineTo(p[0], p[1]); else ctx.moveTo(p[0], p[1]); pen = true; };
    const seg = (ta, pa, tb, pb, depth) => {
      if (!pa || !pb) { // refine towards an undefined point a little, then stop the line there
        if (depth < maxDepth && (pa || pb)) { const tm = (ta + tb) / 2, pm = toS(fx(tm)); seg(ta, pa, tm, pm, depth + 1); seg(tm, pm, tb, pb, depth + 1); return; }
        emit(pb); return;
      }
      const M = 60, off = (pa[0] < -M && pb[0] < -M) || (pa[0] > W + M && pb[0] > W + M) || (pa[1] < -M && pb[1] < -M) || (pa[1] > H + M && pb[1] > H + M);
      if (off) { pen = false; emit(pb); return; }
      const d = Math.hypot(pb[0] - pa[0], pb[1] - pa[1]);
      if (d > 3 && depth < maxDepth) { const tm = (ta + tb) / 2, pm = toS(fx(tm)); seg(ta, pa, tm, pm, depth + 1); seg(tm, pm, tb, pb, depth + 1); return; }
      if (d > 24) { pen = false; } // still a big gap after refining: a jump, not a curve
      emit(pb);
    };
    let tp = a, pp = toS(fx(a)); emit(pp);
    for (let k = 1; k <= N; k++) { const t = a + (b - a) * k / N, pt = toS(fx(t)); seg(tp, pp, t, pt, 0); tp = t; pp = pt; }
    ctx.stroke();
  };
  ctx.lineWidth = 1.4; ctx.setLineDash([]);
  const col = it.row.color;
  for (let k = Math.ceil(x0 / step); k * step <= x1; k++) line(t => it.f(k * step, t), y0, y1, hexA(col, k % 2 ? 0.45 : 0.9));
  for (let k = Math.ceil(y0 / step); k * step <= y1; k++) line(t => it.f(t, k * step), x0, x1, hexA('#2d70b3', k % 2 ? 0.35 : 0.75));
}
function arrow(x1, y1, x2, y2, col, lw) {
  const X1 = sx(x1), Y1 = sy(y1), X2 = sx(x2), Y2 = sy(y2), a = Math.atan2(Y2 - Y1, X2 - X1), L = Math.hypot(X2 - X1, Y2 - Y1), hl = Math.min(14 + lw * 2, L * 0.6);
  ctx.strokeStyle = col; ctx.fillStyle = col; ctx.lineWidth = lw; ctx.lineCap = 'round'; ctx.setLineDash([]);
  ctx.beginPath(); ctx.moveTo(X1, Y1); ctx.lineTo(X2 - Math.cos(a) * hl * 0.8, Y2 - Math.sin(a) * hl * 0.8); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(X2, Y2); ctx.lineTo(X2 - hl * Math.cos(a - 0.38), Y2 - hl * Math.sin(a - 0.38)); ctx.lineTo(X2 - hl * Math.cos(a + 0.38), Y2 - hl * Math.sin(a + 0.38)); ctx.closePath(); ctx.fill();
}
function drawXform(it) {
  const M = it.m.rows, a = M[0][0], b = M[0][1], c = M[1][0], d = M[1][1], col = it.row.color;
  if (![a, b, c, d].every(v => typeof v === 'number')) return;
  const T = (x, y) => [a * x + b * y, c * x + d * y];
  const R = Math.ceil(Math.max(Math.abs(mx(0)), Math.abs(mx(W)), Math.abs(my(0)), Math.abs(my(H))) * 2) + 2, n = Math.min(R, 40);
  ctx.lineWidth = 1; ctx.strokeStyle = hexA(col, 0.35); ctx.beginPath();
  for (let k = -n; k <= n; k++) { let p = T(k, -n), q = T(k, n); ctx.moveTo(sx(p[0]), sy(p[1])); ctx.lineTo(sx(q[0]), sy(q[1])); p = T(-n, k); q = T(n, k); ctx.moveTo(sx(p[0]), sy(p[1])); ctx.lineTo(sx(q[0]), sy(q[1])); }
  ctx.stroke();
  const sq = [T(0, 0), T(1, 0), T(1, 1), T(0, 1)]; ctx.fillStyle = hexA(col, 0.22); ctx.beginPath(); sq.forEach((p, i) => i ? ctx.lineTo(sx(p[0]), sy(p[1])) : ctx.moveTo(sx(p[0]), sy(p[1]))); ctx.closePath(); ctx.fill();
  arrow(0, 0, a, c, '#388c46', 3); arrow(0, 0, b, d, '#c74440', 3);
  const det = a * d - b * c, cxp = sx((a + b) / 2), cyp = sy((c + d) / 2);
  ctx.font = '13px Arial'; ctx.fillStyle = PAL().ink; ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillText(`det = ${fmtC(det)}`, cxp, cyp);
}
function draw() {
  const P = PAL();
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = P.bg; ctx.fillRect(0, 0, W, H);
  const vis = items.filter(visible);
  for (const it of vis) if (it.type === 'domain') { try { drawDomain(it); } catch (e) { } }
  drawGrid();
  const x0 = mx(0), x1 = mx(W), y0 = my(H), y1 = my(0);
  const PJ = state.set.projector ? 1.6 : 1;
  // geometry is cached per item and view: redraws for hover, trace or styling reuse it
  const live = interacting(), hq = HQ(), mcell = hq ? (live ? 4 : 2) : (live ? 7 : 4), dens = hq ? 2.5 : 1.2, vk = `${V.cx},${V.cy},${V.kx},${V.ky},${W},${H},${state.set.quality}`;
  for (const it of vis) {
    const ik = vk + '|' + (it.row.showIm ? 1 : 0) + '|' + it.row.tmin + '|' + it.row.tmax + '|' + ((it.type === 'implicit' || it.type === 'ineq') ? mcell : '');
    if (it._vk === ik) continue;
    it.paths = null; it.segs = null; it.ipaths = null; it.chains = null;
    try {
      if (it.type === 'fx') {
        const showIm = (it.row.showIm || it.cplx) && it.fim;
        it.paths = sampleExplicit(showIm ? it.fre : it.f, x0, x1, Math.ceil(W * dens), V.ky, it.jumps, y0 - (y1 - y0), y1 + (y1 - y0)).map(toScreenXY);
        if (showIm) it.ipaths = sampleExplicit(it.fim, x0, x1, Math.ceil(W * dens), V.ky, it.jumps, y0 - (y1 - y0), y1 + (y1 - y0)).map(toScreenXY);
      }
      else if (it.type === 'fy') it.paths = sampleExplicit(it.f, y0, y1, Math.ceil(H * dens), V.kx, false, x0 - (x1 - x0), x1 + (x1 - x0)).map(p => { for (let i = 0; i < p.length; i += 2) { const u = p[i]; p[i] = CL(sx(p[i + 1])); p[i + 1] = sy(u); } return simp(p); });
      else if (it.type === 'param' || it.type === 'polar') {
        const r = it.row, isP = it.type === 'polar';
        const t0 = it.trange ? it.trange[0] : r.tmin ?? (it.tdef ? it.tdef[0] : 0), t1 = it.trange ? it.trange[1] : r.tmax ?? (it.tdef ? it.tdef[1] : isP ? 12 * Math.PI : 1);
        const n = Math.round((isP ? Math.min(20000, Math.max(3000, Math.ceil(Math.abs(t1 - t0) * 300))) : it.trange ? 12000 : 3000) * (hq ? 2 : 1));
        const fx = isP ? th => it.f(th / E.ANG) * Math.cos(th) : it.fx, fy = isP ? th => it.f(th / E.ANG) * Math.sin(th) : it.fy;
        it.paths = sampleCurve(fx, fy, t0, t1, n).map(p => { for (let i = 0; i < p.length; i += 2) { p[i] = CL(sx(p[i])); p[i + 1] = CL(sy(p[i + 1])); } return simp(p); });
      }
      else if (it.type === 'implicit') { it.segs = marching(it.g, mcell); it.chains = chainSegs(it.segs).map(simp); }
      else if (it.type === 'ineq') it.segs = it.bounds.map(b => { const s0 = marching(b.g, mcell); return { strict: b.strict, s: s0, c: chainSegs(s0).map(simp) }; });
      it._vk = ik;
    } catch (e) { it.paths = []; it._vk = null; }
  }
  for (const it of vis) {
    const st = styleOf(it), col = st.color;
    if ((it.type === 'fx' || it.type === 'fy') && it.op !== '=' && it.paths) {
      const up = it.op === '>' || it.op === '>=';
      ctx.fillStyle = hexA(col, st.op * 0.75);
      for (const p of it.paths) {
        ctx.beginPath();
        if (it.type === 'fx') { const edge = up ? -10 : H + 10; ctx.moveTo(p[0], edge); for (let i = 0; i < p.length; i += 2) ctx.lineTo(p[i], p[i + 1]); ctx.lineTo(p[p.length - 2], edge); }
        else { const edge = up ? W + 10 : -10; ctx.moveTo(edge, p[1]); for (let i = 0; i < p.length; i += 2) ctx.lineTo(p[i], p[i + 1]); ctx.lineTo(edge, p[p.length - 1]); }
        ctx.closePath(); ctx.fill();
      }
    }
    if (it.type === 'ineq') {
      const cell = live ? (hq ? 3 : 5) : (hq ? 1 : 2), fk = vk + '|' + cell + '|' + col + '|' + st.op;
      if (!it._fill || it._fill.k !== fk) {
        const w = Math.ceil(W / cell), h = Math.ceil(H / cell), cv = it._fill ? it._fill.cv : document.createElement('canvas'), cc = cv.getContext('2d');
        cv.width = w; cv.height = h; const img = cc.createImageData(w, h), d = img.data;
        const n = parseInt(col.slice(1), 16), R = n >> 16 & 255, Gc = n >> 8 & 255, B = n & 255, A = Math.round(255 * st.op * 0.75);
        for (let j = 0; j < h; j++) { const y = my((j + .5) * cell); for (let i = 0; i < w; i++) { if (it.test(mx((i + .5) * cell), y)) { const k = (j * w + i) * 4; d[k] = R; d[k + 1] = Gc; d[k + 2] = B; d[k + 3] = A; } } }
        cc.putImageData(img, 0, 0); it._fill = { k: fk, cv, cell };
      }
      ctx.imageSmoothingEnabled = true; ctx.drawImage(it._fill.cv, 0, 0, it._fill.cv.width * it._fill.cell, it._fill.cv.height * it._fill.cell);
    }
    if (it.type === 'poly') for (const pg of it.polys) {
      if (!pg || !pg.pts || pg.pts.length < 2) continue;
      ctx.beginPath(); pg.pts.forEach((p, i) => i ? ctx.lineTo(sx(p.x), sy(p.y)) : ctx.moveTo(sx(p.x), sy(p.y))); ctx.closePath();
      ctx.fillStyle = hexA(col, st.op * 0.75); ctx.fill();
      if (st.lines) { ctx.strokeStyle = hexA(col, st.lop); ctx.lineWidth = st.lw * PJ; ctx.setLineDash(dashFor(st.ls, st.lw)); ctx.lineJoin = 'round'; ctx.stroke(); ctx.setLineDash([]); }
    }
    if (it.type === 'xform') drawXform(it);
  }
  ctx.lineJoin = 'round'; ctx.lineCap = 'round';
  for (const it of vis) {
    const st = styleOf(it); if (it.type !== 'tablecol' && st.lines === false) continue;
    const sel = it.id === selectedId, lw = (st.lw + (sel ? 0.8 : 0)) * PJ;
    ctx.strokeStyle = hexA(st.color, st.lop ?? 1); ctx.lineWidth = lw;
    const strictFx = (it.type === 'fx' || it.type === 'fy') && (it.op === '<' || it.op === '>');
    const stroke = (paths, dash) => { ctx.setLineDash(dash); ctx.beginPath(); for (const p of paths) { ctx.moveTo(p[0], p[1]); for (let i = 2; i < p.length; i += 2) ctx.lineTo(p[i], p[i + 1]); if (p.length === 2) ctx.lineTo(p[0] + .01, p[1]); } ctx.stroke(); };
    if (it.paths) stroke(it.paths, strictFx ? dashFor('dashed', lw) : dashFor(st.ls, lw));
    if (it.ipaths) stroke(it.ipaths, dashFor('dashed', lw));
    const segList = it.type === 'implicit' ? [{ strict: false, c: it.chains }] : it.type === 'ineq' ? it.segs : [];
    for (const sg of segList) {
      if (!sg || !sg.c) continue;
      ctx.setLineDash(sg.strict ? dashFor('dashed', lw) : dashFor(st.ls, lw)); ctx.beginPath();
      for (const p of sg.c) { ctx.moveTo(p[0], p[1]); for (let i = 2; i < p.length; i += 2) ctx.lineTo(p[i], p[i + 1]); }
      ctx.stroke();
    }
    if (it.type === 'tablecol' && st.lines) {
      ctx.setLineDash(dashFor(st.ls, lw)); ctx.beginPath(); let pen = false;
      for (const p of it.pts) { if (!isFinite(p.x) || !isFinite(p.y)) { pen = false; continue; } const X = sx(p.x), Y = sy(p.y); if (pen) ctx.lineTo(X, Y); else ctx.moveTo(X, Y); pen = true; }
      ctx.stroke();
    }
    ctx.setLineDash([]);
    if (it.type === 'vectors') for (const v of it.vecs) arrow(v.from.x, v.from.y, v.to.x, v.to.y, st.color, st.lw * PJ);
    if (it.type === 'points' && it.row.arrow) for (const p of it.pts) if (isFinite(p.x) && isFinite(p.y)) arrow(0, 0, p.x, p.y, st.color, st.lw * PJ);
  }
  for (const it of vis) {
    if (it.type !== 'points' && it.type !== 'tablecol') continue;
    const st = styleOf(it); if (st.ps === 'none' || st.points === false) continue;
    const drag = it.dx || it.dy;
    for (const p of it.pts) {
      if (!isFinite(p.x) || !isFinite(p.y)) continue;
      const X = sx(p.x), Y = sy(p.y); if (X < -20 || X > W + 20 || Y < -20 || Y > H + 20) continue;
      if (!it.row.arrow) drawPoint(X, Y, st, it.id === selectedId, drag);
      if (st.label || (trace && trace.item === it && trace.pt === p)) labelAt(X, Y, st.label && st.ltext ? st.ltext : `(${fmtC(p.x)}, ${fmtC(p.y)})`);
    }
  }
  for (const it of vis) {
    const st = styleOf(it);
    if (it.type === 'stem' || (it.type === 'points' && it.row.stems)) {
      const pts = [];
      if (it.type === 'stem') { const a = Math.ceil(x0), b = Math.floor(x1); if (b - a <= 4000) for (let n = a; n <= b; n++) { const y = it.f(n); if (Number.isFinite(y)) pts.push({ x: n, y }); } }
      else for (const p of it.pts) if (isFinite(p.x) && isFinite(p.y)) pts.push(p);
      const y0p = CL(sy(0)), r = Math.max(2, Math.min((st.psz || 9) / 2, 0.35 * V.kx)) * PJ;
      ctx.setLineDash([]); ctx.strokeStyle = hexA(st.color, st.lop ?? 1); ctx.lineWidth = Math.max(1.5, Math.min(st.lw, 0.25 * V.kx + 1)) * PJ; ctx.beginPath();
      for (const p of pts) { const X = sx(p.x); if (X < -10 || X > W + 10) continue; ctx.moveTo(X, y0p); ctx.lineTo(X, CL(sy(p.y))); }
      ctx.stroke();
      if (it.type === 'stem' && st.points !== false) for (const p of pts) { const X = sx(p.x), Y = sy(p.y); if (X < -10 || X > W + 10 || Y < -10 || Y > H + 10) continue; drawPoint(X, Y, { ...st, psz: r * 2 / PJ }, it.id === selectedId); }
    }
    if (it.type === 'pz') {
      const r = 7 * PJ; ctx.setLineDash([]); ctx.lineWidth = 2.5 * PJ; ctx.strokeStyle = st.color; ctx.lineCap = 'round';
      for (const p of it.poles) { const X = sx(p.re), Y = sy(p.im); ctx.beginPath(); ctx.moveTo(X - r, Y - r); ctx.lineTo(X + r, Y + r); ctx.moveTo(X + r, Y - r); ctx.lineTo(X - r, Y + r); ctx.stroke(); if (st.label) labelAt(X, Y, fmtZ(p.re, p.im)); }
      for (const p of it.zeros) { const X = sx(p.re), Y = sy(p.im); ctx.fillStyle = PAL().bg; ctx.beginPath(); ctx.arc(X, Y, r, 0, 7); ctx.fill(); ctx.stroke(); if (st.label) labelAt(X, Y, fmtZ(p.re, p.im)); }
    }
  }
  pois = computePOIs(vis);
  for (const p of pois) { const X = sx(p.x), Y = sy(p.y); ctx.fillStyle = P.bg; ctx.beginPath(); ctx.arc(X, Y, 5.5, 0, 7); ctx.fill(); ctx.fillStyle = 'rgba(110,110,110,.9)'; ctx.beginPath(); ctx.arc(X, Y, 4, 0, 7); ctx.fill(); }
  const lp = hoverPoi || pinnedPoi;
  if (lp && pois.some(p => Math.abs(p.x - lp.x) < 1e-9 && Math.abs(p.y - lp.y) < 1e-9)) { const X = sx(lp.x), Y = sy(lp.y); ctx.fillStyle = '#555'; ctx.beginPath(); ctx.arc(X, Y, 5.5, 0, 7); ctx.fill(); labelAt(X, Y, `(${fmtC(lp.x)}, ${fmtC(lp.y)})`); }
  if (trace && items.includes(trace.item) && visible(trace.item) && !trace.pt) {
    const X = sx(trace.x), Y = sy(trace.y), st = styleOf(trace.item);
    ctx.fillStyle = P.bg; ctx.beginPath(); ctx.arc(X, Y, 7, 0, 7); ctx.fill();
    ctx.fillStyle = st.color; ctx.beginPath(); ctx.arc(X, Y, 5.5, 0, 7); ctx.fill();
    labelAt(X, Y, trace.text || `(${fmtC(trace.x)}, ${fmtC(trace.y)})`);
  }
  $('#home').hidden = isDefaultView();
  syncWindowInputs();
}
function drawPoint(X, Y, st, sel, drag) {
  const r = (st.psz || 9) / 2 * (state.set.projector ? 1.4 : 1) + (sel ? 1 : 0);
  if (drag) { ctx.fillStyle = hexA(st.color, 0.22); ctx.beginPath(); ctx.arc(X, Y, r + 7, 0, 7); ctx.fill(); }
  ctx.setLineDash([]);
  if (st.ps === 'open') { ctx.fillStyle = PAL().bg; ctx.strokeStyle = st.color; ctx.lineWidth = 2.5; ctx.beginPath(); ctx.arc(X, Y, r, 0, 7); ctx.fill(); ctx.stroke(); }
  else if (st.ps === 'cross') { ctx.strokeStyle = st.color; ctx.lineWidth = 3; ctx.lineCap = 'round'; ctx.beginPath(); ctx.moveTo(X - r, Y - r); ctx.lineTo(X + r, Y + r); ctx.moveTo(X + r, Y - r); ctx.lineTo(X - r, Y + r); ctx.stroke(); }
  else { ctx.fillStyle = st.color; ctx.beginPath(); ctx.arc(X, Y, r, 0, 7); ctx.fill(); }
}
function labelAt(X, Y, text) {
  const fs = state.set.projector ? 19 : 15, P = PAL();
  ctx.font = `${fs}px Arial`; const w = ctx.measureText(text).width;
  let lx = X + 10, ly = Y - 12; if (lx + w > W - 56) lx = X - 10 - w; if (ly < 18) ly = Y + 24;
  ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic'; ctx.lineWidth = 4; ctx.lineJoin = 'round'; ctx.strokeStyle = P.halo; ctx.fillStyle = P.ink;
  ctx.strokeText(text, lx, ly); ctx.fillText(text, lx, ly);
}
function fmtC(v) {
  if (!isFinite(v)) return 'undefined';
  const a = Math.abs(v); if (a < 1e-10) return '0';
  if (a >= 1e6 || a < 1e-4) return v.toExponential(3).replace(/\.?0+e/, 'e');
  const d = Math.max(0, 3 - Math.floor(Math.log10(a)));
  return Number(v.toFixed(d)).toString();
}
function computePOIs(vis) {
  const sel = vis.filter(i => i.id === selectedId && i.type === 'fx' && i.op === '=');
  if (!sel.length) return [];
  const out = [], x0 = mx(0), x1 = mx(W), n = 500, dx = (x1 - x0) / n;
  const push = (x, y) => { if (!isFinite(x) || !isFinite(y)) return; const Y = sy(y); if (Y < -5 || Y > H + 5) return; if (out.some(p => Math.abs(sx(p.x) - sx(x)) < 6 && Math.abs(sy(p.y) - Y) < 6)) return; out.push({ x, y }); };
  const smooth = (a, b) => Math.abs(b - a) * V.ky < H;
  const bisect = (g, a, b) => { let ga = g(a); for (let k = 0; k < 60; k++) { const m = (a + b) / 2, gm = g(m); if (gm === 0) return m; if ((gm > 0) === (ga > 0)) { a = m; ga = gm; } else b = m; } return (a + b) / 2; };
  for (const it of sel) {
    const f = it.f, ys = new Float64Array(n + 1);
    for (let i = 0; i <= n; i++) ys[i] = f(x0 + i * dx);
    for (let i = 0; i < n; i++) { const a = ys[i], b = ys[i + 1]; if (!isFinite(a) || !isFinite(b)) continue; if (a === 0) { const pv = i > 0 ? ys[i - 1] : NaN; if (pv !== 0 && b !== 0 && isFinite(pv)) push(x0 + i * dx, 0); } else if (a * b < 0 && smooth(a, b)) { const r = bisect(f, x0 + i * dx, x0 + (i + 1) * dx); if (Math.abs(f(r)) < 1e-6) push(r, 0); } }
    for (let i = 1; i < n; i++) {
      const a = ys[i - 1], b = ys[i], c = ys[i + 1]; if (!isFinite(a) || !isFinite(b) || !isFinite(c)) continue;
      const isMax = b > a && b > c, isMin = b < a && b < c; if (!(isMax || isMin) || !smooth(a, b) || !smooth(b, c)) continue;
      let lo = x0 + (i - 1) * dx, hi = x0 + (i + 1) * dx; const gr = (Math.sqrt(5) - 1) / 2, sg = isMax ? -1 : 1;
      for (let k = 0; k < 70; k++) { const m1 = hi - gr * (hi - lo), m2 = lo + gr * (hi - lo); if (sg * f(m1) < sg * f(m2)) hi = m2; else lo = m1; }
      const xm = (lo + hi) / 2, fm = f(xm); if (Math.abs(fm - b) * V.ky < 3) push(xm, fm);
    }
    if (x0 < 0 && x1 > 0) push(0, f(0));
    for (const o of vis) {
      if (o === it || o.type !== 'fx' || o.op !== '=') continue;
      const g = x => it.f(x) - o.f(x); let pg = g(x0);
      for (let i = 1; i <= n; i++) { const x = x0 + i * dx, gv = g(x); if (isFinite(pg) && isFinite(gv) && pg * gv < 0 && Math.abs(gv - pg) * V.ky < H) { const r = bisect(g, x - dx, x); if (Math.abs(g(r)) < 1e-6) push(r, it.f(r)); } pg = gv; }
    }
  }
  return out;
}
function distSeg(px, py, x1, y1, x2, y2) { const dx = x2 - x1, dy = y2 - y1, L = dx * dx + dy * dy; let t = L ? ((px - x1) * dx + (py - y1) * dy) / L : 0; t = t < 0 ? 0 : t > 1 ? 1 : t; const qx = x1 + t * dx, qy = y1 + t * dy; return [Math.hypot(px - qx, py - qy), qx, qy]; }
function hitCurve(px, py, tol = 10, only) {
  let best = null;
  for (const it of items) {
    if (!visible(it) || (only && it !== only)) continue;
    const consider = r => { if (r[0] < tol && (!best || r[0] < best.d)) best = { d: r[0], it, qx: r[1], qy: r[2] }; };
    if (it.paths) for (const p of it.paths) for (let i = 0; i + 3 < p.length; i += 2) { const r = distSeg(px, py, p[i], p[i + 1], p[i + 2], p[i + 3]); if (r[0] < tol) consider(r); }
    const segl = it.type === 'implicit' ? [it.segs] : it.type === 'ineq' ? it.segs.map(s => s.s) : [];
    for (const s of segl) { if (!s) continue; for (let i = 0; i < s.length; i += 4) { const r = distSeg(px, py, s[i], s[i + 1], s[i + 2], s[i + 3]); if (r[0] < tol) consider(r); } }
    if (it.type === 'vectors') for (const v of it.vecs) consider(distSeg(px, py, sx(v.from.x), sy(v.from.y), sx(v.to.x), sy(v.to.y)));
    if (it.type === 'poly') for (const pg of it.polys) { if (!pg || !pg.pts) continue; for (let i = 0; i < pg.pts.length; i++) { const a = pg.pts[i], b = pg.pts[(i + 1) % pg.pts.length]; consider(distSeg(px, py, sx(a.x), sy(a.y), sx(b.x), sy(b.y))); } }
  }
  return best;
}
function hitPoint(px, py) {
  let best = null;
  for (const it of items) { if ((it.type !== 'points' && it.type !== 'tablecol') || !visible(it)) continue; for (const p of it.pts) { const d = Math.hypot(sx(p.x) - px, sy(p.y) - py); if (d < 14 && (!best || d < best.d)) best = { d, it, p }; } }
  return best;
}
const hitPoi = (px, py) => pois.find(p => Math.hypot(sx(p.x) - px, sy(p.y) - py) < 9) || null;
function setTrace(it, px, py, qx, qy) {
  if (it.type === 'fx') { const x = mx(px), y = it.f(x); if (Number.isFinite(y)) { trace = { item: it, x, y }; return; } }
  if (it.type === 'fy') { const y = my(py), x = it.f(y); if (Number.isFinite(x)) { trace = { item: it, x, y }; return; } }
  if (qx != null) trace = { item: it, x: mx(qx), y: my(qy) };
}
function domainAt(px, py) {
  for (const it of items) if (it.type === 'domain' && visible(it)) { const re = mx(px), im = my(py), v = it.f(re, im); return { it, re, im, v }; }
  return null;
}

/* ---------- 2D pointer ---------- */
const ptrs = new Map(); let mode = null, last = null, pinch = null, drag = null;
cv.addEventListener('pointerdown', e => {
  cv.setPointerCapture(e.pointerId);
  const r = cv.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
  ptrs.set(e.pointerId, { x: px, y: py });
  closePopups();
  if (ptrs.size === 2) { const [a, b] = [...ptrs.values()]; pinch = { d: Math.hypot(a.x - b.x, a.y - b.y), mx: (a.x + b.x) / 2, my: (a.y + b.y) / 2 }; mode = 'pinch'; trace = null; return; }
  blurAll();
  const hp = hitPoint(px, py);
  if (hp) { select(hp.it.id); if (hp.it.dx || hp.it.dy) { mode = 'drag'; drag = hp.it; } else mode = 'none'; trace = { item: hp.it, x: hp.p.x, y: hp.p.y, pt: hp.p }; requestDraw(); return; }
  const poi = hitPoi(px, py);
  if (poi) { pinnedPoi = poi; mode = 'none'; requestDraw(); return; }
  const hc = hitCurve(px, py, e.pointerType === 'touch' ? 18 : 9);
  if (hc) { select(hc.it.id); mode = 'trace'; setTrace(hc.it, px, py, hc.qx, hc.qy); pinnedPoi = null; requestDraw(); return; }
  if (e.shiftKey || e.altKey) { const dm = domainAt(px, py); if (dm) { select(dm.it.id); trace = { item: dm.it, x: dm.re, y: dm.im, text: `f(${fmtZ(dm.re, dm.im)}) = ${fmtV(dm.v)}` }; requestDraw(); mode = 'none'; return; } }
  mode = 'pan'; last = { x: px, y: py }; trace = null; pinnedPoi = null; select(null); requestDraw();
});
const fmtZ = (re, im) => `${fmtC(re)}${im < 0 ? ' − ' : ' + '}${fmtC(Math.abs(im))}i`;
const fmtV = v => typeof v === 'number' ? fmtC(v) : E.isC(v) ? fmtZ(v.re, v.im) : 'undefined';
cv.addEventListener('pointermove', e => {
  const r = cv.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
  if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, { x: px, y: py });
  if (mode === 'pinch' && ptrs.size === 2) { const [a, b] = [...ptrs.values()], d = Math.hypot(a.x - b.x, a.y - b.y), cx = (a.x + b.x) / 2, cy = (a.y + b.y) / 2; V.cx -= (cx - pinch.mx) / V.kx; V.cy += (cy - pinch.my) / V.ky; zoomAt(cx, cy, d / pinch.d); pinch = { d, mx: cx, my: cy }; return; }
  if (mode === 'pan') { V.cx -= (px - last.x) / V.kx; V.cy += (py - last.y) / V.ky; last = { x: px, y: py }; noteInteract(); requestDraw(); saveSoon(); return; }
  if (mode === 'trace' && trace) { const it = trace.item; if (it.type === 'fx' || it.type === 'fy') setTrace(it, px, py); else { const hc = hitCurve(px, py, 80, it); if (hc) setTrace(it, px, py, hc.qx, hc.qy); } requestDraw(); return; }
  if (mode === 'drag' && drag) { dragPoint(drag, mx(px), my(py)); return; }
  if (!ptrs.size) {
    const poi = hitPoi(px, py); if (poi !== hoverPoi) { hoverPoi = poi; requestDraw(); }
    const hp = hitPoint(px, py);
    cv.style.cursor = hp && (hp.it.dx || hp.it.dy) ? 'move' : (poi || hp || hitCurve(px, py, 7)) ? 'pointer' : 'default';
  }
});
const endPtr = e => { ptrs.delete(e.pointerId); if (ptrs.size < 2 && mode === 'pinch') { mode = ptrs.size ? 'pan' : null; if (ptrs.size) last = [...ptrs.values()][0]; } if (!ptrs.size) { if (mode === 'drag') commit(); mode = null; drag = null; } };
cv.addEventListener('pointerup', endPtr); cv.addEventListener('pointercancel', endPtr);
cv.addEventListener('pointerleave', () => { if (hoverPoi) { hoverPoi = null; requestDraw(); } });
cv.addEventListener('wheel', e => { e.preventDefault(); const r = cv.getBoundingClientRect(), k = e.deltaMode === 1 ? 0.05 : e.deltaMode === 2 ? 1 : 0.0022; zoomAt(e.clientX - r.left, e.clientY - r.top, Math.exp(-e.deltaY * k)); }, { passive: false });
function zoomAt(px, py, f) { noteInteract(); const x = mx(px), y = my(py); V.kx = Math.min(1e13, Math.max(1e-10, V.kx * f)); V.ky = Math.min(1e13, Math.max(1e-10, V.ky * f)); V.cx = x - (px - W / 2) / V.kx; V.cy = y + (py - H / 2) / V.ky; requestDraw(); saveSoon(); }
let zoomAnim = null;
function animateView(to, ms = 260) {
  const from = { ...V }, t0 = performance.now(); cancelAnimationFrame(zoomAnim);
  const step = now => { noteInteract(); const t = Math.min(1, (now - t0) / ms), e = 1 - Math.pow(1 - t, 3); V.cx = from.cx + (to.cx - from.cx) * e; V.cy = from.cy + (to.cy - from.cy) * e; V.kx = from.kx * Math.pow(to.kx / from.kx, e); V.ky = from.ky * Math.pow(to.ky / from.ky, e); requestDraw(); if (t < 1) zoomAnim = requestAnimationFrame(step); else saveSoon(); };
  zoomAnim = requestAnimationFrame(step);
}
$('#zin').onclick = () => state.mode === '3d' ? (g3.zoomBy(1 / 1.5), save3()) : animateView({ cx: V.cx, cy: V.cy, kx: V.kx * 1.6, ky: V.ky * 1.6 });
$('#zout').onclick = () => state.mode === '3d' ? (g3.zoomBy(1.5), save3()) : animateView({ cx: V.cx, cy: V.cy, kx: V.kx / 1.6, ky: V.ky / 1.6 });
$('#home').onclick = () => { if (state.mode === '3d') { g3.setBounds({ xmin: -5, xmax: 5, ymin: -5, ymax: 5, zmin: -5, zmax: 5 }); g3.resetView(); save3(); return; } const k = defaultK(); animateView({ cx: 0, cy: 0, kx: k, ky: k }); };

/* ---------- dragging points ---------- */
function splitTupleLatex(s) {
  s = s.trim(); const m = /^\\left\((.*)\\right\)$/.exec(s); if (!m) return null; const inner = m[1]; let d = 0;
  for (let i = 0; i < inner.length; i++) { if (inner.startsWith('\\left', i)) { d++; i += 4; continue; } if (inner.startsWith('\\right', i)) { d--; i += 5; continue; } const c = inner[i]; if (c === '{') d++; else if (c === '}') d--; else if (c === ',' && d === 0) return [inner.slice(0, i), inner.slice(i + 1)]; }
  return null;
}
function dragPoint(it, x, y) {
  const stx = Math.pow(10, Math.floor(Math.log10(40 / V.kx))), sty = Math.pow(10, Math.floor(Math.log10(40 / V.ky)));
  const rx = Math.round(x / stx) * stx, ry = Math.round(y / sty) * sty, dx = decs(stx), dy = decs(sty), row = it.row;
  let lx = null, ly = null;
  if (it.dx) { if (it.dx.lit) lx = fmtNum(rx, dx); else setVar(it.dx.v, rx, dx); }
  if (it.dy) { if (it.dy.lit) ly = fmtNum(ry, dy); else setVar(it.dy.v, ry, dy); }
  if (lx != null || ly != null) {
    const res = results.get(row.id), body = res && res.kind === 'vardef' ? row.latex.slice(0, row.latex.indexOf('=') + 1) : '';
    const tup = splitTupleLatex(body ? row.latex.slice(body.length) : row.latex);
    if (tup) { row.latex = `${body}\\left(${lx ?? tup[0]},${ly ?? tup[1]}\\right)`; setMF(row); }
  }
  refresh();
}
const decs = st => Math.max(0, -Math.floor(Math.log10(st) + 1e-9));
const fmtNum = (v, d) => { let s = Number(v.toFixed(Math.min(d, 12))).toString(); if (s === '-0') s = '0'; if (/e/.test(s)) s = Number(v).toPrecision(6); return s; };
const nameToLatex = n => { const [b, sub] = n.split('_'); const base = E.GREEK.includes(b) ? '\\' + b : b; return sub ? `${base}_${sub.length > 1 ? '{' + sub + '}' : sub}` : base; };
function setVar(name, v, d) {
  const row = state.rows.find(r => r.type === 'expr' && results.get(r.id)?.kind === 'vardef' && results.get(r.id).name === name);
  if (!row) return;
  if (d == null) d = decs(sliderStep(row));
  row.latex = `${nameToLatex(name)}=${fmtNum(v, d)}`;
  if (v < row.smin) row.smin = Math.floor(v); if (v > row.smax) row.smax = Math.ceil(v);
  setMF(row);
}
const sliderStep = r => { const s = parseFloat(r.sstep); if (s > 0) return s; const range = Math.abs(r.smax - r.smin) || 1; return Math.pow(10, Math.floor(Math.log10(range)) - 2); };

/* ======================= 3D ======================= */
function ensure3D() {
  if (g3) return g3;
  g3 = new window.Graph3D(g3wrap);
  if (state.s3.bounds) g3.setBounds(state.s3.bounds);
  g3.setSettings(state.s3);
  g3.onHover(h => { if (h) select(+String(h.id).split('_')[0], true); });
  return g3;
}
function save3() { if (g3) state.s3.bounds = g3.getBounds(); saveSoon(); }
const built3D = new Set(); let upgrade3D = false, pendingBuilt = [];
function markBuilt3D() { for (const b of pendingBuilt) built3D.add(b); pendingBuilt = []; if (built3D.size > 500) built3D.clear(); }
function draw3D() {
  const g = ensure3D(), b = g.getBounds();
  let k = 0;
  // lower resolution while a slider moves; the full mesh is built once it stops
  const live = interacting(), depVal = v => { const x = E.G[v]; return typeof x === 'number' ? x : JSON.stringify(x); };
  const list = items.filter(it => it.type === '3d' && it.row).map(it => {
    const r = it.row, res = results.get(it.id) || {};
    let gi = { ...it.g };
    if (gi.type === 'points' && r.arrow) gi = { type: 'vectors', vecs: gi.pts.map(p => ({ from: [0, 0, 0], to: p })) };
    const base = [it.id, k, r.latex, JSON.stringify(r.base || ''), (res.deps || []).map(depVal).join(','), r.tmin, r.tmax, r.umin, r.umax, r.vmin, r.vmax, r.cview, state.set.deg, state.set.complex, state.set.quality, !!r.arrow].join('|');
    const heavy = gi.type === 'implicit' || gi.type === 'surface' || gi.type === 'paramSurface';
    // a new or changed surface appears at low resolution first and sharpens a moment later
    if (heavy && HQ() && !live) { if (gi.type === 'implicit') gi.res = 72; else if (gi.type === 'surface') gi.res = 144; else gi.nu = gi.nv = 130; }
    else if (heavy && (live || !built3D.has(base))) { if (gi.type === 'implicit') gi.res = 26; else if (gi.type === 'surface') gi.res = 48; else gi.nu = gi.nv = 45; if (!live) { upgrade3D = true; pendingBuilt.push(base); } }
    else if (heavy && !live) built3D.add(base);
    const sig = [it.id, k, r.latex, JSON.stringify(r.base || ''), (res.deps || []).map(depVal).join(','), r.color, r.op3, r.lw, r.psz, r.cview, it.id === selectedId, gi.res, gi.nu, r.tmin, r.tmax, r.umin, r.umax, r.vmin, r.vmax, state.set.deg, state.set.complex, gi.type].join('|');
    if (gi.w) {
      const mode = r.cview || 'domain', w = gi.w; let lx = NaN, ly = NaN, lre = NaN, lim = NaN;
      const ev = (x, y) => { if (x !== lx || y !== ly) { const v = w(x, y); lx = x; ly = y; lre = typeof v === 'number' ? v : E.isC(v) ? v.re : NaN; lim = typeof v === 'number' ? 0 : E.isC(v) ? v.im : NaN; } };
      gi.f = (x, y) => { ev(x, y); return mode === 'real' ? lre : mode === 'imag' ? lim : mode === 'phase' ? Math.atan2(lim, lre) : Math.hypot(lre, lim); };
      gi.colorFn = (x, y) => {
        ev(x, y); const h = (Math.atan2(lim, lre) / (2 * Math.PI) + 1) % 1, m = Math.hypot(lre, lim), band = Math.log2(m || 1e-300) - Math.floor(Math.log2(m || 1e-300));
        const rgb = hsl2rgb(h, 0.85, mode === 'phase' ? 0.5 : 0.42 + 0.16 * band); return [rgb[0] / 255, rgb[1] / 255, rgb[2] / 255];
      };
      delete gi.w;
    }
    if (gi.cyl) gi.v = [b.zmin, b.zmax];
    if (gi.type === 'paramSurface' && gi.u && gi.u[0] === 0 && gi.u[1] === 10 && !gi.cyl) gi.u = [0, Math.max(Math.abs(b.xmin), Math.abs(b.xmax), Math.abs(b.ymin), Math.abs(b.ymax)) * 1.5];
    return { ...gi, sig, id: it.id + '_' + (k++), color: r.color, opacity: r.op3 ?? 1, hidden: r.hidden, lw: r.lw, size: r.psz, selected: it.id === selectedId };
  });
  // complex surfaces: label the floor axes Re and Im (and the height by the chosen view)
  const cx = items.find(it => it.type === '3d' && it.g.w && it.row && !it.row.hidden);
  const names = cx ? ['Re', 'Im', { domain: '|f|', modulus: '|f|', grid: '|f|', real: 'Re f', imag: 'Im f', phase: 'arg f' }[cx.row.cview || 'domain']] : ['x', 'y', 'z'];
  if (String(g.settings.axisNames || ['x', 'y', 'z']) !== String(names)) g.setSettings({ axisNames: names });
  g.setItems(list); g.invalidate();
  if (upgrade3D) { upgrade3D = false; setTimeout(() => { markBuilt3D(); requestDraw(); }, 40); }
  $('#home').hidden = false;
}

/* ======================= expression list ======================= */
const listEl = $('#list');
const AUTO_OPS = [...E.FN_NAMES, 'pdf', 'cdf', 'lim'].filter(n => n.length > 1 && !['sqrt', 'nthroot', 'cbrt'].includes(n)).join(' ');
const MQCFG = { spaceBehavesLikeTab: true, leftRightIntoCmdGoes: 'up', restrictMismatchedBrackets: true, sumStartsWithNEquals: true, supSubsRequireOperand: true,
  charsThatBreakOutOfSupSub: '+-=<>', autoSubscriptNumerals: true, autoCommands: 'pi theta tau sqrt sum prod int nthroot cbrt alpha beta gamma delta epsilon lambda mu sigma phi omega rho psi', autoOperatorNames: AUTO_OPS, maxDepth: 10 };
let lastMF = null, silent = false;
// Desmos-style typing shortcuts MathQuill lacks: "inf"/"infinity" -> ∞, "->" -> →
function leftChars(mf, n) {
  try { let node = mf.__controller.cursor[-1]; const out = []; for (let k = 0; k < n && node; k++) { out.unshift(node.ctrlSeq ? String(node.ctrlSeq).trim() : ''); node = node[-1]; } return out; } catch (e) { return []; }
}
function smartKeys(mf, el) {
  let swallow = null, swT = 0;
  el.addEventListener('focusout', () => { swallow = null; });
  el.addEventListener('keydown', e => {
    if (e.ctrlKey || e.metaKey || e.altKey || e.key.length !== 1) { swallow = null; return; }
    if (swallow !== null && (performance.now() - swT > 1500 || !mf.latex())) swallow = null;
    if (swallow !== null) { const cand = swallow + e.key; if ('ty'.startsWith(cand) || 'inity'.startsWith(cand)) { e.preventDefault(); e.stopPropagation(); swallow = (cand === 'ty' || cand === 'inity') ? null : cand; return; } swallow = null; }
    if (e.key === '>') { const l = leftChars(mf, 1); if (l[0] === '-' || l[0] === '−') { e.preventDefault(); e.stopPropagation(); mf.keystroke('Backspace'); mf.cmd('\\to'); } return; }
    if (e.key === 'f') { const l = leftChars(mf, 3), n = l.length; if (n >= 2 && l[n - 2] === 'i' && l[n - 1] === 'n' && !/^\\?[a-zA-Z]$/.test(n >= 3 ? l[0] : '')) { e.preventDefault(); e.stopPropagation(); mf.keystroke('Backspace'); mf.keystroke('Backspace'); mf.cmd('\\infty'); swallow = ''; swT = performance.now(); } }
  }, true);
}
const GLYPH = {
  curve: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M3 15c2.5 0 3-7 5.5-7s3.5 9 6 9 3-6 6-6" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round"/></svg>',
  point: '<svg viewBox="0 0 24 24" width="22" height="22"><circle cx="12" cy="12" r="4.2" fill="currentColor"/></svg>',
  fill: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M3 15c2.5 0 3-7 5.5-7s3.5 9 6 9 3-6 6-6V21H3z" fill="currentColor" opacity=".55"/><path d="M3 15c2.5 0 3-7 5.5-7s3.5 9 6 9 3-6 6-6" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg>',
  surface: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M3 14c3-5 6-6 9-3s6 2 9-3v6c-3 5-6 6-9 3s-6-2-9 3z" fill="currentColor"/></svg>',
  vector: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M5 19L17 7" stroke="currentColor" stroke-width="2.6" stroke-linecap="round"/><path d="M19.5 4.5l-1.6 7.2-5.6-5.6z" fill="currentColor"/></svg>',
  complex: '<svg viewBox="0 0 24 24" width="24" height="24"><defs><linearGradient id="cg" x1="0" x2="1"><stop offset="0" stop-color="#f33"/><stop offset=".33" stop-color="#3c3"/><stop offset=".66" stop-color="#36f"/><stop offset="1" stop-color="#f3f"/></linearGradient></defs><circle cx="12" cy="12" r="11" fill="url(#cg)"/></svg>',
  xform: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M5 18l4-12h10l-4 12z" fill="currentColor" opacity=".55"/><path d="M5 18l4-12M5 18h10" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"/></svg>',
};
const FRAC_ICON = '<svg viewBox="0 0 24 24" width="24" height="24"><circle cx="12" cy="12" r="11"/><text x="12" y="10.5" font-size="8.5" text-anchor="middle" fill="#fff" font-family="Times New Roman">a</text><path d="M7.5 12.3h9" stroke="#fff" stroke-width="1.3"/><text x="12" y="19.5" font-size="8.5" text-anchor="middle" fill="#fff" font-family="Times New Roman">b</text></svg>';
const ERR_ICON = '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M12 2.5L1.8 20.5h20.4z" fill="#e8603c" stroke="#e8603c" stroke-width="1.5" stroke-linejoin="round"/><path d="M12 9v5.5" stroke="#fff" stroke-width="2.4" stroke-linecap="round"/><circle cx="12" cy="17.6" r="1.4" fill="#fff"/></svg>';
const PLAY = '<svg viewBox="0 0 24 24" width="24" height="24"><circle cx="12" cy="12" r="10.5" fill="#fff" stroke="#666" stroke-width="1.6"/><path d="M9.5 7.5v9l7-4.5z" fill="#555"/></svg>';
const PAUSE = '<svg viewBox="0 0 24 24" width="24" height="24"><circle cx="12" cy="12" r="10.5" fill="#fff" stroke="#666" stroke-width="1.6"/><path d="M8.6 7.5h2.4v9H8.6zM13 7.5h2.4v9H13z" fill="#555"/></svg>';
const LOOP = '<svg viewBox="0 0 20 14" width="18" height="13"><path d="M2 5h12l-3-3M18 9H6l3 3" fill="none" stroke="#777" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>';
const ICONS = {
  table: '<svg viewBox="0 0 22 20" width="20" height="18"><rect x="1" y="1" width="20" height="18" rx="1.5" fill="none" stroke="currentColor" stroke-width="1.5"/><path d="M1 7h20M1 13h20M11 1v18" stroke="currentColor" stroke-width="1.5"/></svg>',
  dup: '<svg viewBox="0 0 20 20" width="18" height="18"><rect x="6" y="6" width="11" height="12" rx="1.5" fill="none" stroke="currentColor" stroke-width="1.6"/><path d="M4 14V3.5A1.5 1.5 0 015.5 2H13" fill="none" stroke="currentColor" stroke-width="1.6"/></svg>',
  x: '<svg viewBox="0 0 20 20" width="16" height="16"><path d="M4 4l12 12M16 4L4 16" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg>',
};

function buildList() { ensureGhost(); listEl.innerHTML = ''; for (const r of state.rows) { r.el = makeRow(r); listEl.appendChild(r.el); } updateList(); }
function makeRow(r) { return r.type === 'note' ? makeNote(r) : r.type === 'table' ? makeTable(r) : makeExpr(r); }
const gutterHTML = () => `<div class="gut"><span class="idx"></span><button class="ico" aria-label="Show, hide or style"></button><span class="gx"></span></div>`;
const actHTML = (table) => `<div class="acts">${table ? `<button class="a-table" title="Convert to table" aria-label="Convert to table">${ICONS.table}</button>` : ''}<button class="a-dup" title="Duplicate" aria-label="Duplicate">${ICONS.dup}</button><button class="del" title="Delete" aria-label="Delete">${ICONS.x}</button></div>`;
function makeExpr(r) {
  const el = document.createElement('div'); el.className = 'row expr'; el.dataset.id = r.id;
  el.innerHTML = `${gutterHTML()}<div class="bd"><div class="mqw"><span class="mq"></span></div><div class="ex"></div></div>${actHTML(true)}`;
  const span = el.querySelector('.mq');
  r.mf = MQ.MathField(span, { ...MQCFG, handlers: {
    edit: () => { if (silent) return; const l = r.mf.latex(); if (l === r.latex) return; r.latex = l; if (r === state.rows[state.rows.length - 1] && l) ensureGhost(true); markDirty(); refresh(true); },
    enter: () => insertAfter(r, newExpr()), upOutOf: () => focusSibling(r, -1), downOutOf: () => focusSibling(r, 1),
    deleteOutOf: dir => { if (dir === MQ.L && !r.mf.latex()) deleteRow(r, true); },
  } });
  silent = true; r.mf.latex(r.latex); silent = false; smartKeys(r.mf, span);
  span.addEventListener('focusin', () => { el.classList.add('foc'); lastMF = r.mf; select(r.id); });
  span.addEventListener('focusout', () => { el.classList.remove('foc'); updateRow(r); });
  span.addEventListener('keydown', e => {
    if (e.key === '"' && !r.mf.latex()) { e.preventDefault(); e.stopPropagation(); convertToNote(r); }
    else if (e.key === 'Backspace' && !r.mf.latex() && state.rows.indexOf(r) > 0) { e.preventDefault(); e.stopPropagation(); deleteRow(r, true); }
  }, true);
  el.querySelector('.bd').addEventListener('mousedown', e => { if (e.target.closest('.ex') || e.target.closest('.mq')) return; e.preventDefault(); r.mf.focus(); r.mf.moveToRightEnd(); });
  bindRowCommon(r, el);
  return el;
}
function makeNote(r) {
  const el = document.createElement('div'); el.className = 'row note'; el.dataset.id = r.id;
  el.innerHTML = `${gutterHTML()}<div class="bd"><textarea rows="1" placeholder="note" aria-label="Note"></textarea></div>${actHTML(false)}`;
  const ta = el.querySelector('textarea'); ta.value = r.text;
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 'px'; };
  ta.addEventListener('input', () => { r.text = ta.value; fit(); commitSoon(); saveSoon(); markDirty(); });
  ta.addEventListener('keydown', e => {
    if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); insertAfter(r, newExpr()); }
    else if (e.key === 'Backspace' && !ta.value) { e.preventDefault(); deleteRow(r, true); }
    else if (e.key === 'ArrowUp' && ta.selectionStart === 0) { e.preventDefault(); focusSibling(r, -1); }
    else if (e.key === 'ArrowDown' && ta.selectionEnd === ta.value.length) { e.preventDefault(); focusSibling(r, 1); }
  });
  ta.addEventListener('focus', () => { el.classList.add('foc'); select(r.id); });
  ta.addEventListener('blur', () => el.classList.remove('foc'));
  requestAnimationFrame(fit);
  bindRowCommon(r, el);
  return el;
}
function makeTable(r) {
  const el = document.createElement('div'); el.className = 'row table'; el.dataset.id = r.id;
  el.innerHTML = `${gutterHTML()}<div class="bd"><div class="tblwrap"><table class="tbl"></table></div><div class="ex"></div></div>${actHTML(false)}`;
  bindRowCommon(r, el, true);
  r.el = el; buildTable(r);
  return el;
}
function bindRowCommon(r, el, isTable) {
  const ico = el.querySelector('.ico');
  if (!isTable) {
    ico.addEventListener('click', e => {
      e.stopPropagation();
      if (ico.dataset.long) { delete ico.dataset.long; return; }
      const res = results.get(r.id) || {};
      if (state.edit) { openStyle(ico, { row: r }); return; }
      if (ico.classList.contains('frac')) { const forms = valueForms(res); const i = forms.indexOf(r.vfmt); r.vfmt = forms[(i + 1) % forms.length]; updateRow(r); commit(); return; }
      if (!res.graph) return; r.hidden = !r.hidden; updateRow(r); requestDraw(); commit();
    });
    bindStyleOpen(ico, () => ({ row: r }));
  }
  el.querySelector('.del').onclick = () => deleteRow(r, false);
  el.querySelector('.a-dup').onclick = () => { const c = JSON.parse(JSON.stringify(strip(r))); const n = { ...c, id: uid++ }; if (n.type === 'expr') n.color = nextColor(); insertAfter(r, n); refresh(); };
  const tb = el.querySelector('.a-table'); if (tb) tb.onclick = () => convertToTable(r);
  const gut = el.querySelector('.gut');
  gut.addEventListener('pointerdown', e => {
    if (e.target.closest('.ico,.play,.loop')) return;
    const y0 = e.clientY; let started = false, marker = null;
    const move = ev => {
      if (!started && Math.abs(ev.clientY - y0) > 5) { started = true; el.classList.add('dragging'); marker = document.createElement('div'); marker.className = 'dropline'; }
      if (!started) return;
      let before = null; for (const x of [...listEl.querySelectorAll('.row')].filter(x => x !== el)) { const b = x.getBoundingClientRect(); if (ev.clientY < b.top + b.height / 2) { before = x; break; } }
      if (before) listEl.insertBefore(marker, before); else listEl.appendChild(marker);
    };
    const up = () => {
      window.removeEventListener('pointermove', move); window.removeEventListener('pointerup', up);
      if (!started) { focusRow(r); return; }
      el.classList.remove('dragging');
      const nextEl = marker.nextElementSibling; marker.remove();
      state.rows.splice(state.rows.indexOf(r), 1);
      const j = nextEl ? state.rows.findIndex(x => x.el === nextEl) : state.rows.length;
      state.rows.splice(j < 0 ? state.rows.length : j, 0, r);
      if (nextEl) listEl.insertBefore(el, nextEl); else listEl.appendChild(el);
      ensureGhost(true); refresh(); commit();
    };
    window.addEventListener('pointermove', move); window.addEventListener('pointerup', up);
  });
}
function bindStyleOpen(ico, target) {
  let lt = null;
  ico.addEventListener('contextmenu', e => { e.preventDefault(); openStyle(ico, target()); });
  ico.addEventListener('pointerdown', () => { lt = setTimeout(() => { ico.dataset.long = '1'; openStyle(ico, target()); }, 450); });
  ['pointerup', 'pointerleave'].forEach(ev => ico.addEventListener(ev, () => clearTimeout(lt)));
}
function tableDims(r) { const nrows = Math.max(0, ...r.cols.map(c => { let n = c.cells.length; while (n > 0 && !String(c.cells[n - 1]).trim()) n--; return n; })); return nrows + 1; }
function buildTable(r) {
  const tbl = r.el.querySelector('table'); tbl.innerHTML = '';
  const nr = tableDims(r), cols = [...r.cols, null];
  const thead = document.createElement('tr'); r.hmf = []; r.cmf = [];
  cols.forEach((c, ci) => {
    const th = document.createElement('th');
    th.innerHTML = `<div class="thd">${ci > 0 && c ? `<button class="ico on" style="--c:${c.color}" aria-label="Column style">${GLYPH.point}</button>` : ''}<span class="mq"></span><span class="w" hidden>${ERR_ICON}</span></div>`;
    if (!c) th.style.opacity = '.55';
    thead.appendChild(th);
    const span = th.querySelector('.mq');
    const mf = MQ.MathField(span, { ...MQCFG, handlers: {
      edit: () => { if (silent) return; const l = mf.latex(); if (!c) { if (!l) return; r.cols.push({ latex: l, cells: [], ...colStyle() }); buildTable(r); r.hmf[ci].focus(); r.hmf[ci].moveToRightEnd(); refresh(true); return; } c.latex = l; refresh(true); },
      enter: () => focusCell(r, ci, 0), downOutOf: () => focusCell(r, ci, 0), upOutOf: () => focusSibling(r, -1),
    } });
    silent = true; mf.latex(c ? c.latex : ''); silent = false; smartKeys(mf, span);
    span.addEventListener('focusin', () => { lastMF = mf; select(r.id); });
    r.hmf[ci] = mf;
    const ico = th.querySelector('.ico');
    if (ico) { ico.onclick = () => { if (ico.dataset.long) { delete ico.dataset.long; return; } if (state.edit) { openStyle(ico, { row: r, col: ci }); return; } c.hidden = !c.hidden; updateRow(r); requestDraw(); commit(); }; bindStyleOpen(ico, () => ({ row: r, col: ci })); }
  });
  tbl.appendChild(thead);
  for (let ri = 0; ri < nr; ri++) {
    const tr = document.createElement('tr'); if (ri === nr - 1) tr.className = 'ghostr';
    cols.forEach((c, ci) => {
      const td = document.createElement('td'); tr.appendChild(td); if (!c) return;
      td.innerHTML = '<span class="cell"></span>';
      const span = td.firstChild;
      const mf = MQ.MathField(span, { ...MQCFG, handlers: {
        edit: () => { if (silent) return; c.cells[ri] = mf.latex(); if (ri === nr - 1 && mf.latex()) { buildTable(r); focusCell(r, ci, ri, true); } refresh(true); },
        enter: () => focusCell(r, ci, ri + 1), downOutOf: () => focusCell(r, ci, ri + 1), upOutOf: () => ri ? focusCell(r, ci, ri - 1) : r.hmf[ci].focus(),
        moveOutOf: dir => focusCell(r, ci + (dir === MQ.R ? 1 : -1), ri),
      } });
      silent = true; mf.latex(c.cells[ri] || ''); silent = false; smartKeys(mf, span);
      span.addEventListener('focusin', () => { lastMF = mf; select(r.id); });
      span.addEventListener('keydown', e => { if (e.key === 'Tab') { e.preventDefault(); e.stopPropagation(); focusCell(r, ci + (e.shiftKey ? -1 : 1), ri); } }, true);
      (r.cmf[ci] = r.cmf[ci] || [])[ri] = mf;
      td.addEventListener('mousedown', e => { if (e.target === td) { e.preventDefault(); mf.focus(); } });
    });
    tbl.appendChild(tr);
  }
  updateRow(r);
}
function focusCell(r, ci, ri, end) { if (ci < 0 || ci >= r.cols.length) return; if (ri >= tableDims(r)) { focusSibling(r, 1); return; } const mf = r.cmf[ci] && r.cmf[ci][ri]; if (mf) { mf.focus(); if (end) mf.moveToRightEnd(); } }
function setMF(r) { if (r.mf && r.mf.latex() !== r.latex) { silent = true; r.mf.latex(r.latex); silent = false; } }
function focusRow(r) { if (r.type === 'expr') { r.mf.focus(); r.mf.moveToRightEnd(); } else if (r.type === 'note') r.el.querySelector('textarea').focus(); else if (r.type === 'table') r.hmf[0].focus(); }
function focusSibling(r, d) { const i = state.rows.indexOf(r) + d; if (i >= 0 && i < state.rows.length) focusRow(state.rows[i]); }
function insertAfter(r, nr) { const i = state.rows.indexOf(r); state.rows.splice(i + 1, 0, nr); nr.el = makeRow(nr); r.el.after(nr.el); updateList(); focusRow(nr); commit(); }
function deleteRow(r, focusPrev) {
  const i = state.rows.indexOf(r); if (i < 0) return;
  r.playing = false; state.rows.splice(i, 1); r.el.remove();
  if (selectedId === r.id) selectedId = null; if (trace && trace.item.row === r) trace = null;
  ensureGhost(true); refresh(); commit(); markDirty();
  if (focusPrev && i > 0) focusRow(state.rows[i - 1]);
}
function convertToNote(r) { const i = state.rows.indexOf(r); const n = newNote(''); state.rows.splice(i, 1, n); n.el = makeRow(n); r.el.replaceWith(n.el); ensureGhost(true); refresh(); commit(); focusRow(n); }
function ensureGhost(append) { const last = state.rows[state.rows.length - 1]; if (!last || last.type !== 'expr' || last.latex.trim() !== '') { const nr = newExpr(); colorIdx--; const used = state.rows.filter(r => (r.type === 'expr' && r.latex.trim()) || r.type === 'table').length; nr.color = COLORS[used % COLORS.length]; colorIdx = used; state.rows.push(nr); if (append) { nr.el = makeRow(nr); listEl.appendChild(nr.el); } } }
function select(id) {
  if (selectedId === id) return;
  selectedId = id;
  for (const r of state.rows) r.el && r.el.classList.toggle('sel', r.id === id);
  const r = state.rows.find(r => r.id === id);
  if (r && r.el && !r.el.contains(document.activeElement)) r.el.scrollIntoView({ block: 'nearest' });
  pinnedPoi = null; if (state.mode === '2d') requestDraw();
}
function blurAll() { const a = document.activeElement; if (a && a !== document.body && listEl.contains(a)) a.blur(); }
function updateList() {
  state.rows.forEach((r, i) => { if (!r.el) { r.el = makeRow(r); listEl.appendChild(r.el); } r.el.querySelector('.idx').textContent = i + 1; updateRow(r); });
  $('#undoBtn').disabled = hIdx <= 0; $('#redoBtn').disabled = hIdx >= hist.length - 1;
  document.body.classList.toggle('editing', state.edit);
}
function glyphFor(r, res) {
  const its = items.filter(i => i.id === r.id);
  if (res.complexFn) return 'complex';
  if (its.some(i => i.type === 'xform')) return 'xform';
  if (its.some(i => i.type === 'vectors' || (i.type === '3d' && i.g.type === 'vectors'))) return 'vector';
  if (its.some(i => i.type === '3d' && ['surface', 'paramSurface', 'implicit'].includes(i.g.type))) return 'surface';
  if (res.point || its.some(i => i.type === 'points' || i.type === 'stem' || i.type === 'pz' || (i.type === '3d' && i.g.type === 'points'))) return 'point';
  if (its.some(i => i.type === 'ineq' || i.type === 'poly' || ((i.type === 'fx' || i.type === 'fy') && i.op !== '='))) return 'fill';
  return 'curve';
}
function valueForms(res) {
  const f = ['dec']; if (res.frac && !/^-?\d+$/.test(res.frac) && !E.isC(res.value)) f.push('frac');
  if (res.exact && res.exact !== res.frac && !/^-?\d+$/.test(res.exact)) f.push('exact');
  return f;
}
function updateRow(r) {
  const el = r.el; if (!el) return;
  const res = results.get(r.id) || {};
  el.classList.toggle('sel', r.id === selectedId);
  if (r.type === 'note') return;
  if (r.type === 'table') return updateTable(r, res);
  const last = r === state.rows[state.rows.length - 1], focused = el.classList.contains('foc');
  el.classList.toggle('ghost', last && !r.latex.trim());
  el.style.setProperty('--c', r.color);
  const ico = el.querySelector('.ico'), gx = el.querySelector('.gx'), ex = el.querySelector('.ex');
  ico.className = 'ico'; ico.title = ''; let ih = '';
  const forms = (typeof res.value === 'number' || E.isC(res.value)) && !res.error ? valueForms(res) : ['dec'];
  if (state.edit && !res.error && res.graph) { ico.classList.add('on', 'plain'); }
  else if (res.error && !focused) { ico.classList.add('err'); ih = ERR_ICON; ico.title = res.error; }
  else if (res.error) ico.classList.add('none');
  else if (res.graph) { const g = glyphFor(r, res); ih = GLYPH[g]; ico.classList.add(r.hidden ? 'off' : 'on'); if (g === 'complex') ico.classList.add('cx'); ico.title = (r.hidden ? 'Show' : 'Hide') + ' · right-click or hold for style'; }
  else if (forms.length > 1) { ico.classList.add('frac'); if (r.vfmt !== 'dec') ico.classList.add('act'); ih = FRAC_ICON; ico.title = 'Switch between decimal, fraction and exact form'; }
  else ico.classList.add('none');
  if (ico.dataset.ih !== ih) { ico.innerHTML = ih; ico.dataset.ih = ih; }
  if (res.slider) {
    if (!gx.firstChild) { gx.innerHTML = `<button class="play" aria-label="Play">${PLAY}</button><button class="loop" aria-label="Animation direction" title="Animation: back and forth">${LOOP}</button>`; gx.firstChild.onclick = () => { r.playing = !r.playing; r.dir = r.dir || 1; updateRow(r); if (r.playing) startAnim(); }; }
    gx.firstChild.innerHTML = r.playing ? PAUSE : PLAY;
  } else { gx.innerHTML = ''; r.playing = false; }
  let kind = res.error ? (res.missing && res.missing.length ? 'miss' : (focused ? '' : 'err')) : res.slider ? 'slider' : res.reg ? 'reg' : res.sym ? 'sym' : (res.value !== undefined) ? 'val' : res.domain ? 'dom' : '';
  if (res.point && res.value === undefined && !res.error && !res.sym && state.mode === '2d') kind = 'pt';
  const sig = kind + '|' + (kind === 'miss' ? res.missing.join(',') : '') + (res.symFree ? '|f' : '');
  if (ex.dataset.sig !== sig) { ex.dataset.sig = sig; ex.innerHTML = ''; }
  if (kind === 'err') { ex.innerHTML = `<div class="errmsg"></div>`; ex.firstChild.textContent = res.error; }
  else if (kind === 'miss' && !ex.firstChild) {
    ex.innerHTML = `<div class="sugg"><span>add slider:</span>${res.missing.map(v => `<button class="${res.missing.length === 1 ? 'one' : ''}" data-v="${esc(v)}"></button>`).join('')}${res.missing.length > 1 ? '<button class="all" data-all="1">all</button>' : ''}</div>`;
    ex.querySelectorAll('button[data-v]').forEach(b => MQ.StaticMath(b).latex(nameToLatex(b.dataset.v)));
    ex.querySelectorAll('button').forEach(b => b.onclick = () => addSliders(r, b.dataset.all ? res.missing : [b.dataset.v]));
  }
  else if (kind === 'val') {
    if (!ex.firstChild) ex.innerHTML = `<div class="valrow"><span class="eq">=</span><span class="val"></span></div>`;
    const box = ex.querySelector('.val'), v = res.value;
    const f = E.isC(v) && !r.vfmtTouched && forms.includes('exact') ? 'exact' : forms.includes(r.vfmt) ? r.vfmt : 'dec';
    box.classList.toggle('cyc', forms.length > 1); box.title = forms.length > 1 ? 'Click to switch decimal / exact form' : '';
    box.onclick = () => { if (forms.length < 2) return; const i = forms.indexOf(f); r.vfmt = forms[(i + 1) % forms.length]; r.vfmtTouched = true; updateRow(r); commit(); };
    ex.querySelector('.eq').hidden = typeof v === 'number' && Number.isNaN(v);
    const key = f + '|' + E.fmt(v) + (res.exact || '');
    if (box.dataset.k !== key) {
      box.dataset.k = key;
      if (f !== 'dec') { box.innerHTML = '<span></span>'; MQ.StaticMath(box.firstChild).latex(f === 'frac' ? res.frac : res.exact); }
      else box.innerHTML = E.fmt(v);
    }
  }
  else if (kind === 'sym') {
    if (!ex.firstChild) ex.innerHTML = `<div class="valrow"><span class="eq">=</span><span class="val sym"><span></span></span></div><div class="sugg free" hidden></div>`;
    const box = ex.querySelector('.val'); if (box.dataset.k !== res.sym) { box.dataset.k = res.sym; MQ.StaticMath(box.firstChild).latex(res.sym); }
    ex.querySelector('.eq').hidden = !!res.symNoEq;
    const sg = ex.querySelector('.sugg.free'), miss = res.symFree && res.missing ? res.missing : [];
    if (sg.dataset.m !== miss.join(',')) {
      sg.dataset.m = miss.join(','); sg.hidden = !miss.length;
      sg.innerHTML = miss.length ? `<span>add slider:</span>${miss.map(v => `<button data-v="${esc(v)}"></button>`).join('')}${miss.length > 1 ? '<button class="all" data-all="1">all</button>' : ''}` : '';
      sg.querySelectorAll('button[data-v]').forEach(b => MQ.StaticMath(b).latex(nameToLatex(b.dataset.v)));
      sg.querySelectorAll('button').forEach(b => b.onclick = () => addSliders(r, b.dataset.all ? miss : [b.dataset.v]));
    }
  }
  else if (kind === 'pt') {
    if (!ex.firstChild) { ex.innerHTML = `<label class="lbl"><input type="checkbox"> Label</label>`; const cb = ex.querySelector('input'); cb.onchange = () => { r.label = cb.checked; requestDraw(); commit(); }; }
    ex.querySelector('input').checked = !!r.label;
  }
  else if (kind === 'reg') {
    const ps = res.reg.params.map(([p, v]) => `<span><i>${esc(E.dispName(p))}</i> = ${E.fmt(v)}</span>`).join('');
    ex.innerHTML = `<div class="reg"><h5>PARAMETERS</h5><div class="ps">${ps}</div><h5>STATISTICS</h5><div class="ps"><span><i>R</i><sup>2</sup> = ${E.fmt(res.reg.r2)}</span>${res.reg.r !== undefined && res.reg.params.length === 2 ? `<span><i>r</i> = ${E.fmt(res.reg.r)}</span>` : ''}</div></div>`;
  }
  else if (kind === 'slider') sliderUI(r, res, ex);
  else if (kind === 'dom') domainUI(r, res, ex);
  { const want = res.kind === 'fndef' && !res.error && res.recursive && (!res.ownBase || (r.base && r.base.some(b => b.a || b.v)));
    let bx = ex.querySelector('.base'); if (want) baseUI(r, res, ex); else if (bx) bx.remove(); }
  { const its = items.filter(i => i.id === r.id), hasPt = !res.error && r.type === 'expr' && its.some(i => i.type === 'points' || (i.type === '3d' && i.g.type === 'points'));
    let pa = ex.querySelector('.ptarrow');
    if (hasPt && !pa) {
      pa = document.createElement('label'); pa.className = 'ptarrow'; pa.title = 'Draw as an arrow from the origin instead of a point';
      pa.innerHTML = '<input type="checkbox" aria-label="Draw as an arrow"><span>Arrow</span>'; ex.appendChild(pa);
      const cb = pa.querySelector('input'); cb.addEventListener('mousedown', e => e.stopPropagation());
      cb.onchange = () => { r.arrow = cb.checked; requestDraw(); commit(); };
    } else if (!hasPt && pa) { pa.remove(); pa = null; }
    if (pa) pa.querySelector('input').checked = !!r.arrow; }
  if (res.complexFn && !res.error) {
    if (ex.querySelector('.cview') && ex.querySelector('.cview').dataset.m !== state.mode) ex.querySelector('.cview').remove();
    // a small dropdown in the row picks how the complex function is shown
    const opts = state.mode === '3d' ? [['domain', 'Height |f|'], ['real', 'Height Re f'], ['imag', 'Height Im f'], ['phase', 'Height arg f']] : [['domain', 'Domain coloring'], ['phase', 'Phase'], ['modulus', 'Modulus'], ['real', 'Real part'], ['imag', 'Imaginary part'], ['grid', 'Grid map']];
    if (!ex.querySelector('.cview')) {
      const d = document.createElement('div'); d.className = 'cview'; d.dataset.m = state.mode;
      d.innerHTML = `<button class="cvbtn" aria-haspopup="listbox" aria-expanded="false" title="How to show this complex function"><span class="cvl"></span><svg width="9" height="6" viewBox="0 0 9 6"><path d="M1 1l3.5 3.5L8 1" fill="none" stroke="currentColor" stroke-width="1.5"/></svg></button><div class="cvmenu" role="listbox" hidden>${opts.map(([k, l]) => `<button role="option" data-k="${k}"><i>✓</i>${l}</button>`).join('')}</div>`;
      ex.appendChild(d);
      const btn = d.querySelector('.cvbtn'), menu = d.querySelector('.cvmenu');
      const close = () => { menu.hidden = true; btn.setAttribute('aria-expanded', 'false'); document.removeEventListener('pointerdown', outside, true); };
      const outside = e => { if (!d.contains(e.target)) close(); };
      btn.onclick = e => { e.stopPropagation(); const open = menu.hidden; if (open) { menu.hidden = false; btn.setAttribute('aria-expanded', 'true'); document.addEventListener('pointerdown', outside, true); } else close(); };
      menu.querySelectorAll('button').forEach(b => b.onclick = e => { e.stopPropagation(); r.cview = b.dataset.k; close(); updateRow(r); requestDraw(); commit(); });
    }
    const cur = opts.find(o => o[0] === (r.cview || 'domain')) || opts[0];
    ex.querySelector('.cview .cvl').textContent = cur[1];
    ex.querySelectorAll('.cview .cvmenu button').forEach(b => b.classList.toggle('on', b.dataset.k === cur[0]));
  }
}
function domainUI(r, res, ex) {
  const v = res.domain;
  if (v === 'uv') {
    if (!ex.firstChild) { ex.innerHTML = `<div class="dom"><input data-k="umin"> ≤ <i>u</i> ≤ <input data-k="umax"></div><div class="dom"><input data-k="vmin"> ≤ <i>v</i> ≤ <input data-k="vmax"></div>`; bindDom(r, ex); }
    ex.querySelectorAll('input').forEach(i => { if (document.activeElement !== i) i.value = r[i.dataset.k] != null ? fmtNum(r[i.dataset.k], 4) : (/min/.test(i.dataset.k) ? String(res.ddef ? res.ddef[0] : 0) : String(res.ddef ? res.ddef[1] : 1)); });
    return;
  }
  const isP = v === 'θ';
  if (!ex.firstChild) { ex.innerHTML = `<div class="dom"><input data-k="tmin"> ≤ <i>${v}</i> ≤ <input data-k="tmax"></div>`; bindDom(r, ex); }
  const [a, b] = ex.querySelectorAll('input');
  if (document.activeElement !== a) a.value = r.tmin != null ? fmtNum(r.tmin, 4) : String(res.ddef ? res.ddef[0] : 0);
  if (document.activeElement !== b) b.value = r.tmax != null ? fmtNum(r.tmax, 4) : res.ddef ? String(res.ddef[1]) : (isP ? '12π' : '1');
}
function bindDom(r, ex) { ex.querySelectorAll('input').forEach(l => { l.setAttribute('aria-label', l.dataset.k); l.addEventListener('change', () => { const val = evalConst(l.value); r[l.dataset.k] = isFinite(val) ? val : null; refresh(); commit(); }); l.addEventListener('keydown', e => { if (e.key === 'Enter') l.blur(); }); }); }
const fitW = inp => { inp.style.width = Math.max(40, (inp.value.length || 1) * 8.5 + 14) + 'px'; };
// base cases for a recursive function, typed in small boxes under it: f(0) = 1, f(1) = 1, …
function baseUI(r, res, ex) {
  const p0 = res.params && res.params.length === 1 ? res.params[0] : null, real = p0 && !['n', 'k', 'm', 'i'].includes(p0);
  if (!Array.isArray(r.base) || !r.base.length) r.base = [{ a: real ? `${E.dispName(p0)}≤0` : '0', v: '' }];
  let bx = ex.querySelector('.base');
  const nm = esc(E.dispName(res.name)), sig = r.base.length + '|' + nm;
  if (!bx || bx.dataset.sig !== sig) {
    if (!bx) { bx = document.createElement('div'); bx.className = 'base'; ex.appendChild(bx); }
    bx.dataset.sig = sig;
    bx.innerHTML = `<span class="bh">base case${r.base.length > 1 ? 's' : ''}</span>` + r.base.map((b, i) => `<span class="bc"><i>${nm}</i>(<input data-i="${i}" data-k="a" aria-label="Base case input" placeholder="0">)&thinsp;=&thinsp;<input data-i="${i}" data-k="v" aria-label="Base case value" placeholder="?">${r.base.length > 1 ? `<button class="rm" data-i="${i}" aria-label="Remove base case">×</button>` : ''}</span>`).join('') + `<button class="add" aria-label="Add a base case">+</button>`;
    bx.querySelectorAll('input').forEach(inp => {
      inp.addEventListener('input', () => { inp.value = inp.value.replace(/<=/g, '≤').replace(/>=/g, '≥'); r.base[+inp.dataset.i][inp.dataset.k] = inp.value; fitW(inp); refresh(); commitSoon(); });
      inp.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); inp.blur(); } e.stopPropagation(); });
    });
    bx.querySelectorAll('.rm').forEach(b => b.onclick = () => { r.base.splice(+b.dataset.i, 1); refresh(); commit(); });
    bx.querySelector('.add').onclick = () => { const last = r.base[r.base.length - 1], n = Number(last && last.a); r.base.push({ a: Number.isFinite(n) && String(last.a).trim() !== '' ? String(n + 1) : '', v: '' }); refresh(); commit(); setTimeout(() => { const ins = ex.querySelectorAll('.base input[data-k="v"]'); ins[ins.length - 1]?.focus(); }); };
  }
  bx.querySelectorAll('input').forEach(inp => { if (document.activeElement !== inp) inp.value = r.base[+inp.dataset.i][inp.dataset.k] ?? ''; fitW(inp); });
  bx.title = real ? `Base cases: a value like ${E.dispName(p0)}(0) = 1, or a range like ${E.dispName(p0)} ≤ 0 (the value may use ${E.dispName(p0)}) so the curve is defined for every ${E.dispName(p0)}` : 'Base cases: f(0) = 1; + adds another';
  const empty = !r.base.some(b => String(b.v ?? '').trim()); bx.classList.toggle('need', empty);
}
function sliderUI(r, res, ex) {
  const cur = res.slider.value;
  if (cur < r.smin) r.smin = Math.floor(cur); if (cur > r.smax) r.smax = Math.ceil(cur);
  if (!ex.querySelector('.sl')) {
    ex.innerHTML = `<div class="sl"><button class="lim" data-k="smin"></button><div class="trk"><input type="range" aria-label="Slider"></div><button class="lim" data-k="smax"></button></div><div class="slx"><input data-k="smin" aria-label="Minimum"><span>≤</span><span class="nm"></span><span>≤</span><input data-k="smax" aria-label="Maximum"><label>Step: <input data-k="sstep" aria-label="Step"></label></div>`;
    const rng = ex.querySelector('[type=range]'), slx = ex.querySelector('.slx');
    rng.addEventListener('input', () => { noteInteract(); setVar(res.slider.name, +rng.value); refresh(); });
    rng.addEventListener('change', commit);
    ex.querySelectorAll('.lim').forEach(b => b.onclick = () => { ex.classList.add('limopen'); slx.querySelector(`[data-k=${b.dataset.k}]`).focus(); });
    slx.querySelectorAll('input').forEach(l => {
      l.addEventListener('change', () => { const k = l.dataset.k; if (k === 'sstep') r.sstep = l.value.trim(); else { const v = evalConst(l.value); if (isFinite(v)) r[k] = v; } if (r.smin >= r.smax) r.smax = r.smin + 1; refresh(); commit(); });
      l.addEventListener('keydown', e => { if (e.key === 'Enter') { l.blur(); ex.classList.remove('limopen'); } });
      l.addEventListener('blur', () => setTimeout(() => { if (!ex.contains(document.activeElement)) ex.classList.remove('limopen'); }, 0));
    });
  }
  const rng = ex.querySelector('[type=range]'), [bmin, bmax] = ex.querySelectorAll('.lim'), slx = ex.querySelector('.slx');
  rng.min = r.smin; rng.max = r.smax; rng.step = sliderStep(r);
  if (document.activeElement !== rng) rng.value = cur;
  bmin.textContent = fmtNum(r.smin, 6); bmax.textContent = fmtNum(r.smax, 6);
  const [i1, i2, i3] = slx.querySelectorAll('input');
  if (document.activeElement !== i1) i1.value = fmtNum(r.smin, 6); if (document.activeElement !== i2) i2.value = fmtNum(r.smax, 6); if (document.activeElement !== i3) i3.value = r.sstep || '';
  const nm = slx.querySelector('.nm'); if (nm.dataset.n !== res.slider.name) { nm.dataset.n = res.slider.name; nm.innerHTML = '<span></span>'; MQ.StaticMath(nm.firstChild).latex(nameToLatex(res.slider.name)); }
}
function updateTable(r, res) {
  const ths = r.el.querySelectorAll('th');
  r.cols.forEach((c, ci) => {
    const info = res.cols && res.cols[ci] || {}, th = ths[ci]; if (!th) return;
    const ico = th.querySelector('.ico'); if (ico) { ico.style.setProperty('--c', c.color); ico.classList.toggle('on', !c.hidden); ico.classList.toggle('off', !!c.hidden); }
    const w = th.querySelector('.w'); w.hidden = !info.error; w.title = info.error || '';
    const rowsEls = r.el.querySelectorAll('tr');
    if (info.computed && info.values) for (let ri = 1; ri < rowsEls.length; ri++) {
      const td = rowsEls[ri].children[ci]; if (!td) continue; td.classList.add('comp');
      const mf = r.cmf[ci] && r.cmf[ci][ri - 1];
      if (mf && !c.cells[ri - 1]) { const v = info.values[ri - 1]; const t = v === undefined ? '' : E.fmt(v, false).replace('−', '-'); if (mf.latex() !== t) { silent = true; mf.latex(t); silent = false; } }
    }
  });
  const ex = r.el.querySelector('.ex'), err = res.cols && res.cols.find(c => c.error);
  ex.innerHTML = err ? `<div class="errmsg"></div>` : ''; if (err) ex.firstChild.textContent = err.error;
}
function addSliders(r, names) { const add = names.map(n => newExpr(`${nameToLatex(n)}=1`)); const i = state.rows.indexOf(r); state.rows.splice(i + 1, 0, ...add); let prev = r.el; add.forEach(nr => { nr.el = makeRow(nr); prev.after(nr.el); prev = nr.el; }); refresh(); commit(); }
function evalConst(s) { try { const a = E.parse(String(s).replace(/π/g, '\\pi ').replace(/τ/g, '\\tau ').replace(/∞/g, '\\infty ')); if (!a) return NaN; const v = E.compile(a)(E.S, []); return typeof v === 'number' ? v : NaN; } catch (e) { return NaN; } }

/* ---------- style menu (Desmos layout) ---------- */
const stylem = $('#stylem');
function openStyle(anchor, tgt) {
  const { row, col } = tgt, o = col != null ? row.cols[col] : row, res = results.get(row.id) || {};
  const its = items.filter(i => i.id === row.id);
  const is3 = state.mode === '3d';
  const isPt = col != null || res.point || its.some(i => i.type === 'points' || i.type === 'stem' || i.type === 'pz');
  const isFill = its.some(i => i.type === 'ineq' || i.type === 'poly' || ((i.type === 'fx' || i.type === 'fy') && i.op !== '='));
  const isSurf = its.some(i => i.type === '3d' && ['surface', 'paramSurface', 'implicit'].includes(i.g.type));
  const hasLines = !isPt || col != null;
  const L = d => `<svg width="22" height="22" viewBox="0 0 22 22"><path d="M4 18L18 4" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" ${d}/></svg>`;
  const tog = (k, on, label) => `<div class="sh"><span>${label}</span><button class="tg ${on ? 'on' : ''}" data-tg="${k}" aria-label="${label}"><i></i></button></div>`;
  let h = '';
  if (res.complexFn) h += `<div class="sec"><div class="sh"><span>${is3 ? 'Surface height' : 'Complex view'}</span></div><div class="seg2">${(is3 ? [['domain', '|f|'], ['real', 'Re f'], ['imag', 'Im f'], ['phase', 'arg f']] : [['domain', 'Domain'], ['phase', 'Phase'], ['modulus', '|f|'], ['real', 'Re'], ['imag', 'Im'], ['grid', 'Grid']]).map(([k, l]) => `<button data-k="cview" data-v="${k}" class="${(o.cview || 'domain') === k ? 'on' : ''}">${l}</button>`).join('')}</div></div>`;
  if (hasLines && !res.complexFn) {
    h += `<div class="sec">${tog('lines', o.lines !== false, 'Lines')}
      <div class="rowi"><label class="ni" title="Opacity"><svg width="16" height="16"><rect x="1" y="4" width="9" height="9" fill="#999"/><rect x="6" y="1" width="9" height="9" fill="#ccc" opacity=".8"/></svg><input data-n="lop" value="${o.lop ?? 1}" aria-label="Line opacity"></label>
      <div class="seg3">${['solid', 'dashed', 'dotted'].map((s, i) => `<button data-k="ls" data-v="${s}" class="${o.ls === s ? 'on' : ''}" title="${s}">${L(['', 'stroke-dasharray="4 3.5"', 'stroke-dasharray="0.1 4"'][i])}</button>`).join('')}</div></div>
      <div class="rowi"><label class="ni" title="Thickness"><svg width="16" height="16"><path d="M1 4h14M1 8.5h14M1 13h14" stroke="#888" stroke-width="2"/></svg><input data-n="lw" value="${o.lw}" aria-label="Line thickness"></label></div></div>`;
  }
  if (isPt) h += `<div class="sec">${tog('points', o.points !== false, 'Points')}<div class="rowi"><label class="ni" title="Size"><svg width="16" height="16"><circle cx="8" cy="8" r="5" fill="#888"/></svg><input data-n="psz" value="${o.psz}" aria-label="Point size"></label>
    <div class="seg3">${[['point', '<circle cx="11" cy="11" r="5" fill="currentColor"/>'], ['open', '<circle cx="11" cy="11" r="5" fill="none" stroke="currentColor" stroke-width="2.2"/>'], ['cross', '<path d="M6 6l10 10M16 6L6 16" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/>']].map(([k, s]) => `<button data-k="ps" data-v="${k}" class="${o.ps === k ? 'on' : ''}"><svg width="22" height="22">${s}</svg></button>`).join('')}</div></div></div>`;
  if (isFill) h += `<div class="sec"><div class="sh"><span>Fill</span></div><div class="rowi"><label class="ni" title="Fill opacity"><svg width="16" height="16"><rect x="2" y="2" width="12" height="12" fill="#aaa"/></svg><input data-n="op" value="${o.op}" aria-label="Fill opacity"></label></div></div>`;
  if (isSurf) h += `<div class="sec"><div class="sh"><span>Surface</span></div><div class="rowi"><label class="ni" title="Opacity"><svg width="16" height="16"><rect x="2" y="2" width="12" height="12" fill="#aaa"/></svg><input data-n="op3" value="${o.op3 ?? 1}" aria-label="Surface opacity"></label></div></div>`;
  if (!is3 && col == null && its.some(i => i.type === 'fx' && i.fim) && state.set.complex) h += `<div class="sec">${tog('showIm', !!o.showIm, 'Real &amp; imaginary parts')}</div>`;
  if (isPt && col == null && !is3 && its.some(i => i.type === 'points')) h += `<div class="sec">${tog('stems', !!o.stems, 'Stems (lines to the axis)')}</div>`;
  if (isPt && col == null && !is3) h += `<div class="sec">${tog('label', !!o.label, 'Label')}<input class="lt" data-t="ltext" placeholder="(x, y) by default" value="${esc(o.ltext || '')}" ${o.label ? '' : 'hidden'}></div>`;
  h += `<div class="sw">${SWATCHES.map(c => `<button data-c="${c}" class="${c === o.color ? 'on' : ''}" style="background:${c}" aria-label="Colour ${c}"></button>`).join('')}</div>`;
  stylem.innerHTML = h; stylem.hidden = false;
  const b = anchor.getBoundingClientRect(), hh = stylem.offsetHeight;
  stylem.style.left = Math.min(window.innerWidth - 262, b.right + 8) + 'px';
  stylem.style.top = Math.max(6, Math.min(window.innerHeight - hh - 6, b.top - 10)) + 'px';
  const upd = () => { requestDraw(); updateRow(row); saveSoon(); commitSoon(); };
  stylem.querySelectorAll('[data-c]').forEach(x => x.onclick = () => { o.color = x.dataset.c; stylem.querySelectorAll('[data-c]').forEach(y => y.classList.toggle('on', y === x)); upd(); });
  stylem.querySelectorAll('[data-k]').forEach(x => x.onclick = () => { o[x.dataset.k] = x.dataset.v; stylem.querySelectorAll(`[data-k=${x.dataset.k}]`).forEach(y => y.classList.toggle('on', y === x)); upd(); });
  stylem.querySelectorAll('[data-n]').forEach(x => x.oninput = () => { const v = parseFloat(x.value); if (isFinite(v)) { o[x.dataset.n] = ['lop', 'op', 'op3'].includes(x.dataset.n) ? Math.max(0, Math.min(1, v)) : Math.max(0, v); upd(); } });
  stylem.querySelectorAll('[data-tg]').forEach(x => x.onclick = () => { const k = x.dataset.tg; const cur = (k === 'lines' || k === 'points') ? o[k] !== false : !!o[k]; o[k] = !cur; x.classList.toggle('on', !cur); const lt = stylem.querySelector('.lt'); if (lt) lt.hidden = !o.label; upd(); });
  stylem.querySelectorAll('[data-t]').forEach(x => x.oninput = () => { o[x.dataset.t] = x.value; upd(); });
}
function convertToTable(row) {
  const res = results.get(row.id); let rhs = row.latex;
  const m = /^\s*(?:y|[a-zA-Z](?:_\{?\w+\}?)?\\left\(x\\right\))\s*=(.*)$/.exec(row.latex);
  if (m) rhs = m[1];
  if (res && res.kind === 'fndef') rhs = row.latex.slice(0, row.latex.indexOf('=')).replace(/\\left\(x\\right\)/, '\\left(x_1\\right)');
  else rhs = rhs.replace(/(\\operatorname\{[^}]*\}|\\[a-zA-Z]+)|x(?!_)/g, (s, cmd) => cmd ? cmd : 'x_1');
  const t = newTable([{ latex: 'x_1', cells: ['-2', '-1', '0', '1', '2'], ...colStyle(), color: row.color }, { latex: rhs, cells: [], ...colStyle(), color: row.color }]);
  insertAfter(row, t); refresh();
}
const strip = r => { const o = {}; for (const k in r) if (!['el', 'mf', 'hmf', 'cmf', 'playing', 'dir'].includes(k)) o[k] = r[k]; return o; };

/* ---------- keypad (Desmos layout) ---------- */
const keypad = $('#keypad');
let kTab = 'main';
const K = (label, act, cls = '') => ({ label, act, cls });
function renderKeypad() {
  const is3 = state.mode === '3d';
  const left = [[K('<i>x</i>', 'x'), K('<i>y</i>', 'y'), is3 ? K('<i>z</i>', 'z') : K('<i>i</i>', 'i'), K('<i>a</i><sup>b</sup>', '^')], [K('(', '('), K(')', ')'), K('&lt;', '<'), K('&gt;', '>')], [K('|<i>a</i>|', '|'), K(',', ','), K('≤', 'cmd:\\le'), K('≥', 'cmd:\\ge')], [K('A B C', 'tab:abc', 'g u'), K('∞', 'cmd:\\infty', 'g'), K('√', 'cmd:\\sqrt'), K('π', 'cmd:\\pi')]];
  const mid = [[K('7', '7', 'n'), K('8', '8', 'n'), K('9', '9', 'n'), K('÷', '/')], [K('4', '4', 'n'), K('5', '5', 'n'), K('6', '6', 'n'), K('×', '*')], [K('1', '1', 'n'), K('2', '2', 'n'), K('3', '3', 'n'), K('−', '-')], [K('0', '0', 'n'), K('.', '.', 'n'), K('=', '='), K('+', '+')]];
  const grid = (rows, cls = '') => `<div class="kg ${cls}">${rows.map(r => r.map(k => `<button class="k ${k.cls}" data-a="${esc(k.act)}">${k.label}</button>`).join('')).join('')}</div>`;
  let h = '';
  if (kTab === 'main') h = grid(left, 'l') + grid(mid, 'm') + `<div class="kg r"><button class="k g u wide" data-a="tab:fn">functions</button><button class="k g" data-a="key:Left">←</button><button class="k g" data-a="key:Right">→</button><button class="k g wide" data-a="key:Backspace">⌫</button><button class="k b wide" data-a="enter">↵</button></div>`;
  else if (kTab === 'abc') {
    const rows = ['qwertyuiop', 'asdfghjkl', 'zxcvbnm'];
    h = `<div class="kg abc">${rows.map(r => `<div class="kr">${[...r].map(c => `<button class="k" data-a="${c}"><i>${c}</i></button>`).join('')}</div>`).join('')}<div class="kr"><button class="k g u" data-a="tab:main">1 2 3</button><button class="k g" data-a="_"><i>a</i><sub>b</sub></button><button class="k g" data-a="!">!</button><button class="k g" data-a="cmd:\\theta"><i>θ</i></button><button class="k g" data-a="'">′</button><button class="k g" data-a="key:Backspace">⌫</button><button class="k b" data-a="enter">↵</button></div></div>`;
  } else {
    const F = {
      'TRIG FUNCTIONS': ['sin', 'cos', 'tan', 'csc', 'sec', 'cot'], 'INVERSE TRIG': ['sin⁻¹', 'cos⁻¹', 'tan⁻¹', 'csc⁻¹', 'sec⁻¹', 'cot⁻¹'],
      'CALCULUS': ['d/dx', "f′", 'dⁿ/dxⁿ', '∫', '∫ (indef)', 'Σ', 'Π', 'lim', 'exp', 'ln', 'log', 'logₐ'],
      'CAS': ['simplify', 'expand', 'factor'],
      'STATISTICS': ['mean', 'median', 'min', 'max', 'quartile', 'quantile', 'stdev', 'stdevp', 'var', 'mad', 'cov', 'corr', 'spearman', 'total', 'length'],
      'LIST OPERATIONS': ['[1...n]', 'sort', 'shuffle', 'unique', 'join', 'random'],
      'LINEAR ALGEBRA': ['matrix', 'det', 'inv', 'transpose', 'rref', 'trace', 'rank', 'eigenvalues', 'identity', 'dot', 'cross', 'norm', 'unit', 'proj', 'angle', 'vector', 'transform'],
      'COMPLEX': ['i', 'real', 'imag', 'conj', 'arg', 'abs'],
      'SIGNALS & SYSTEMS': ['u(t)', 'rect', 'tri', 'sinc', 'ramp', 'square', 'sawtooth', 'triangle', 'j', 'cis', 'phasor', 'fourier', 'ifourier', 'laplace', 'conv', 'fft', 'ifft', 'polezero', 'poles', 'zeros', 'bodemag', 'bodephase', 'nyquist'],
      'DISTRIBUTIONS': ['normaldist', 'tdist', 'binomialdist', 'poissondist', 'uniformdist', 'pdf', 'cdf'],
      'HYPERBOLIC': ['sinh', 'cosh', 'tanh', 'csch', 'sech', 'coth'],
      'NUMBER THEORY': ['lcm', 'gcd', 'mod', 'floor', 'ceil', 'round', 'sign', 'ⁿ√', 'n!', 'nCr', 'nPr'], 'GEOMETRY': ['polygon', 'distance', 'midpoint'], 'REGRESSION': ['~'],
    };
    h = `<div class="fpanel">${Object.entries(F).map(([t, fs]) => `<h5>${t}</h5>` + fs.map(f => `<button class="k fk" data-a="fn:${esc(f)}">${esc(f)}</button>`).join('')).join('')}</div><div class="kg r"><button class="k g u wide" data-a="tab:main">1 2 3</button><button class="k g u wide" data-a="tab:abc">A B C</button><button class="k g wide" data-a="key:Backspace">⌫</button><button class="k b wide" data-a="enter">↵</button></div>`;
  }
  keypad.innerHTML = h;
  keypad.querySelectorAll('[data-a]').forEach(b => { b.addEventListener('mousedown', e => e.preventDefault()); b.onclick = () => keyAct(b.dataset.a); });
}
function targetMF() { if (lastMF && document.contains(lastMF.el())) return lastMF; const r = state.rows.find(r => r.type === 'expr' && !r.latex) || state.rows[state.rows.length - 1]; return r && r.mf; }
function keyAct(a) {
  if (a.startsWith('tab:')) { kTab = a.slice(4); renderKeypad(); return; }
  const mf = targetMF(); if (!mf) return; mf.focus();
  const fn = n => { mf.typedText(n); mf.typedText('('); };
  if (a.startsWith('cmd:')) mf.cmd(a.slice(4));
  else if (a.startsWith('key:')) mf.keystroke(a.slice(4));
  else if (a === 'enter') { const r = state.rows.find(r => r.mf === mf); if (r) insertAfter(r, newExpr()); }
  else if (a.startsWith('fn:')) {
    const f = a.slice(3);
    const map = { 'd/dx': () => mf.write('\\frac{d}{dx}'), 'dⁿ/dxⁿ': () => mf.write('\\frac{d^{n}}{dx^{n}}'), "f′": () => mf.typedText("f'("), '∫': () => mf.cmd('\\int'), '∫ (indef)': () => { mf.cmd('\\int'); mf.keystroke('Right'); mf.keystroke('Right'); }, 'Σ': () => mf.cmd('\\sum'), 'Π': () => mf.cmd('\\prod'),
      'lim': () => mf.write('\\operatorname{lim}_{x\\to\\infty}'), 'u(t)': () => mf.typedText('u('), 'j': () => mf.typedText('j'), 'i': () => mf.typedText('i'), 'logₐ': () => { mf.write('\\log_{ }'); mf.keystroke('Left'); }, '[1...n]': () => { mf.typedText('['); mf.typedText('1...'); }, 'ⁿ√': () => mf.cmd('\\nthroot'), 'n!': () => mf.typedText('!'), '~': () => mf.cmd('\\sim'),
      'pdf': () => mf.typedText('.pdf('), 'cdf': () => mf.typedText('.cdf('), 'i': () => mf.typedText('i'), 'matrix': () => mf.typedText('[[1,0],[0,1]]'), 'abs': () => mf.typedText('|'),
      'sin⁻¹': () => fn('arcsin'), 'cos⁻¹': () => fn('arccos'), 'tan⁻¹': () => fn('arctan'), 'csc⁻¹': () => fn('arccsc'), 'sec⁻¹': () => fn('arcsec'), 'cot⁻¹': () => fn('arccot') };
    if (map[f]) map[f](); else fn(f);
  }
  else mf.typedText(a);
}
function toggleKeypad(show) { keypad.hidden = !show; $('#kbtn').classList.toggle('open', show); if (show) { kTab = 'main'; renderKeypad(); } }
$('#kbtn').onclick = () => toggleKeypad(keypad.hidden);

/* ---------- slider animation ---------- */
let animOn = false, animT = 0;
function startAnim() { if (animOn) return; animOn = true; animT = performance.now(); requestAnimationFrame(animStep); }
function animStep(now) {
  const dt = Math.min(0.1, (now - animT) / 1000); animT = now;
  const playing = state.rows.filter(r => r.playing && results.get(r.id)?.slider);
  if (!playing.length) { animOn = false; return; }
  noteInteract();
  for (const r of playing) { const sl = results.get(r.id).slider, range = r.smax - r.smin; let v = sl.value + r.dir * range * dt / 4; if (v > r.smax) { v = r.smax; r.dir = -1; } if (v < r.smin) { v = r.smin; r.dir = 1; } sl.value = v; setVar(sl.name, v); }
  refresh(); requestAnimationFrame(animStep);
}

/* ======================= refresh / history / storage ======================= */
let histTimer = null;
function refresh(typing) {
  analyze(); updateList();
  if (trace && !items.includes(trace.item)) {
    const ni = items.find(p => p.id === trace.item.id && p.sub === trace.item.sub && p.col === trace.item.col);
    if (ni && ni.type !== 'domain') { const pt = trace.pt; trace.item = ni; if (ni.type === 'fx') { const y = ni.f(trace.x); if (isFinite(y)) trace.y = y; } else if (pt && ni.pts) { trace.pt = ni.pts[0]; trace.x = ni.pts[0].x; trace.y = ni.pts[0].y; } } else trace = null;
  }
  requestDraw(); if (typing) commitSoon(); saveSoon();
}
const hist = []; let hIdx = -1;
const snap = () => JSON.stringify({ rows: state.rows.map(strip) });
function commitSoon() { clearTimeout(histTimer); histTimer = setTimeout(commit, 600); }
function commit() { clearTimeout(histTimer); histTimer = null; const s = snap(); if (hist[hIdx] === s) return; hist.splice(hIdx + 1); hist.push(s); if (hist.length > 300) hist.shift(); hIdx = hist.length - 1; $('#undoBtn').disabled = hIdx <= 0; $('#redoBtn').disabled = true; }
function restore(s) {
  const d = JSON.parse(s); state.rows.forEach(r => r.playing = false);
  state.rows = d.rows.map(x => ({ ...x })); uid = Math.max(uid, ...state.rows.map(r => r.id + 1));
  while (state.rows.length > 1 && state.rows[state.rows.length - 1].type === 'expr' && !state.rows[state.rows.length - 1].latex && state.rows[state.rows.length - 2].type === 'expr' && !state.rows[state.rows.length - 2].latex) state.rows.pop();
  selectedId = null; trace = null; analyze(); buildList(); requestDraw(); saveSoon();
}
function undo() { if (histTimer) commit(); if (hIdx > 0) { hIdx--; restore(hist[hIdx]); updateList(); } }
function redo() { if (hIdx < hist.length - 1) { hIdx++; restore(hist[hIdx]); updateList(); } }
$('#undoBtn').onclick = undo; $('#redoBtn').onclick = redo;
document.addEventListener('keydown', e => {
  const mod = e.ctrlKey || e.metaKey, k = e.key.toLowerCase();
  if (mod && k === 'z' && !e.shiftKey) { e.preventDefault(); undo(); }
  else if (mod && (k === 'y' || (k === 'z' && e.shiftKey))) { e.preventDefault(); redo(); }
  else if (mod && k === 's') { e.preventDefault(); saveFile(); }
  else if (mod && k === 'o') { e.preventDefault(); $('#fileIn').click(); }
  else if (e.key === 'Escape') { closePopups(); blurAll(); }
});
const KEY = 'graphcalc-v3'; let saveT = null;
const serial = () => ({ v: 3, rows: state.rows.map(strip), view: { ...V }, title: state.title, set: state.set, s3: state.s3, mode: state.mode });
function saveSoon() { clearTimeout(saveT); saveT = setTimeout(() => { try { localStorage.setItem(KEY, JSON.stringify(serial())); } catch (e) { } }, 300); }
function loadData(d) {
  state.rows.forEach(r => r.playing = false);
  state.rows = (d.rows || []).map(r => r.type === 'expr' ? { ...STYLE(), vfmt: 'dec', ...r } : { ...r });
  uid = Math.max(1, ...state.rows.map(r => r.id + 1)); colorIdx = state.rows.length;
  if (d.view && d.view.kx) Object.assign(V, d.view); else { V.cx = V.cy = 0; V.kx = V.ky = defaultK(); }
  state.title = d.title || 'Untitled Graph'; Object.assign(state.set, d.set || {}); Object.assign(state.s3, d.s3 || {});
  state.mode = d.mode === '3d' ? '3d' : '2d';
}
function load() { try { const d = JSON.parse(localStorage.getItem(KEY) || 'null'); if (!d) return false; loadData(d); return true; } catch (e) { return false; } }
let dirty = false;
function markDirty() { if (!dirty) { dirty = true; $('#saveBtn').classList.add('on'); } }
function saveFile() {
  try {
    const blob = new Blob([JSON.stringify(serial(), null, 1)], { type: 'application/json' });
    const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = (state.title || 'graph').replace(/[^\w\- ]+/g, '') + '.json';
    document.body.appendChild(a); a.click(); setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 500);
    dirty = false; $('#saveBtn').classList.remove('on');
  } catch (e) { }
}
$('#saveBtn').onclick = saveFile;
$('#fileIn').onchange = async e => { const f = e.target.files[0]; if (!f) return; try { loadData(JSON.parse(await f.text())); titleEl.value = state.title; applyMode(); analyze(); buildList(); requestDraw(); commit(); } catch (err) { } e.target.value = ''; };

/* ======================= menus, settings, mode ======================= */
function closePopups() { stylem.hidden = true; ['#menu', '#help', '#settings', '#addMenu'].forEach(s => $(s).hidden = true); }
document.addEventListener('pointerdown', e => {
  if (!e.target.closest('#stylem') && !e.target.closest('.ico')) stylem.hidden = true;
  if (!e.target.closest('#menu') && !e.target.closest('#menuBtn')) $('#menu').hidden = true;
  if (!e.target.closest('#help') && !e.target.closest('#helpBtn')) $('#help').hidden = true;
  if (!e.target.closest('#settings') && !e.target.closest('#wrench')) $('#settings').hidden = true;
  if (!e.target.closest('#addMenu') && !e.target.closest('#addBtn')) $('#addMenu').hidden = true;
});
const addMenu = $('#addMenu');
addMenu.innerHTML = `<button data-t="expr"><i class="ami" style="font:italic 17px 'Times New Roman'">f(x)</i>expression</button><button data-t="note"><i class="ami" style="font:bold 20px Georgia">“</i>note</button><button data-t="table"><i class="ami">${ICONS.table}</i>table</button>`;
addMenu.querySelectorAll('button').forEach(b => b.onclick = () => {
  addMenu.hidden = true;
  const t = b.dataset.t, r = t === 'note' ? newNote() : t === 'table' ? newTable() : newExpr();
  const ghost = state.rows[state.rows.length - 1];
  const i = ghost && ghost.type === 'expr' && !ghost.latex ? state.rows.length - 1 : state.rows.length;
  state.rows.splice(i, 0, r); r.el = makeRow(r);
  if (state.rows[i + 1]) listEl.insertBefore(r.el, state.rows[i + 1].el); else listEl.appendChild(r.el);
  ensureGhost(true); refresh(); commit(); focusRow(r);
});
$('#addBtn').onclick = () => { addMenu.hidden = !addMenu.hidden; };
$('#editBtn').onclick = () => { state.edit = true; closePopups(); updateList(); };
$('#doneBtn').onclick = () => { state.edit = false; stylem.hidden = true; updateList(); };
$('#delAllBtn').onclick = () => { state.rows.forEach(r => r.playing = false); colorIdx = 0; state.rows = [newExpr()]; selectedId = null; trace = null; state.edit = false; analyze(); buildList(); requestDraw(); commit(); saveSoon(); };
$('#collapseBtn').onclick = () => { $('#panel').classList.add('collapsed'); $('#expand').hidden = false; };
$('#expand').onclick = () => { $('#panel').classList.remove('collapsed'); $('#expand').hidden = true; };
$('#wrench').onclick = () => { const s = $('#settings'); s.hidden = !s.hidden; if (!s.hidden) buildSettings(); };
const titleEl = $('#title');
titleEl.oninput = () => { state.title = titleEl.value; document.title = (titleEl.value || 'Untitled Graph') + ' | ' + ((window.BRAND && window.BRAND.tabTitle) || ''); saveSoon(); };
titleEl.onkeydown = e => { if (e.key === 'Enter') titleEl.blur(); };
$('#resizer').addEventListener('pointerdown', e => {
  e.preventDefault(); const x0 = e.clientX, w0 = $('#panel').offsetWidth;
  const mv = ev => document.documentElement.style.setProperty('--pw', Math.max(260, Math.min(window.innerWidth - 200, w0 + ev.clientX - x0)) + 'px');
  const up = () => { window.removeEventListener('pointermove', mv); window.removeEventListener('pointerup', up); };
  window.addEventListener('pointermove', mv); window.addEventListener('pointerup', up);
});
const chk = (k, on, label, attr = 's') => `<label class="ck"><input type="checkbox" data-${attr}="${k}" ${on ? 'checked' : ''}><span>${label}</span></label>`;
const toggleHTML = (k, on, label, attr = 's') => `<div class="trow"><span>${label}</span><button class="tg ${on ? 'on' : ''}" data-${attr}t="${k}" aria-label="${label}"><i></i></button></div>`;
function buildSettings() {
  const s = state.set, el = $('#settings');
  if (state.mode === '3d') {
    const b = g3 ? g3.getBounds() : { xmin: -5, xmax: 5 }, s3 = state.s3;
    el.innerHTML = `<div class="persp"><svg width="20" height="20" viewBox="0 0 20 20"><path d="M3 6l7-3 7 3v9l-7 3-7-3z M3 6l7 3 7-3 M10 9v9" fill="none" stroke="#777" stroke-width="1.3"/></svg><input type="range" min="0" max="1" step="0.01" value="${s3.perspective}" data-p aria-label="Perspective"><svg width="20" height="20" viewBox="0 0 20 20"><path d="M2 5l8-3 8 4v9l-8 3-8-4z M2 5l8 4 8-3 M10 9v9" fill="none" stroke="#777" stroke-width="1.3"/></svg></div>
      <div class="sep"></div><div class="bnd">All Bounds: <input data-bd="lo" value="${fmtC(b.xmin)}" aria-label="Lower bound"> to <input data-bd="hi" value="${fmtC(b.xmax)}" aria-label="Upper bound"></div>
      <div class="sep"></div>${toggleHTML('axes', s3.axes, 'Axes &amp; Grid', '3')}
      <div class="ckrow">${chk('grid', s3.grid, 'XY plane', '3')}${chk('nums', s3.nums, 'Numbers', '3')}${chk('labels', s3.labels, 'Labels', '3')}</div>
      <div class="ckrow">${chk('box', s3.box, 'Box', '3')}${chk('mesh', s3.mesh, 'Mesh', '3')}${chk('polar', s3.gridType === 'polar', 'Polar grid', '3')}</div>
      <div class="sep"></div>${toggleHTML('complex', s.complex, 'Complex Mode')}
      <div class="sep"></div><div class="seg"><button data-a="rad" class="${s.deg ? '' : 'on'}">Radians</button><button data-a="deg" class="${s.deg ? 'on' : ''}">Degrees</button></div>
      <div class="sep"></div><div class="qrow"><span>Graphics</span><div class="seg"><button data-a="qfast" class="${s.quality === 'fast' ? 'on' : ''}" title="Faster drawing, slightly coarser curves">Fast</button><button data-a="qhigh" class="${s.quality !== 'fast' ? 'on' : ''}" title="Smooth curves and sharper surfaces">High quality</button></div></div>`;
    el.querySelector('[data-p]').oninput = e => { state.s3.perspective = +e.target.value; g3.setSettings({ perspective: state.s3.perspective }); saveSoon(); };
    el.querySelectorAll('[data-bd]').forEach(i => i.onchange = () => { const lo = evalConst(el.querySelector('[data-bd=lo]').value), hi = evalConst(el.querySelector('[data-bd=hi]').value); if (isFinite(lo) && isFinite(hi) && hi > lo) { g3.setBounds({ xmin: lo, xmax: hi, ymin: lo, ymax: hi, zmin: lo, zmax: hi }); save3(); requestDraw(); } });
    el.querySelectorAll('[data-3]').forEach(c => c.onchange = () => { const k = c.dataset['3']; if (k === 'polar') state.s3.gridType = c.checked ? 'polar' : 'cartesian'; else state.s3[k] = c.checked; g3.setSettings(state.s3); saveSoon(); });
    el.querySelectorAll('[data-3t]').forEach(c => c.onclick = () => { const k = c.dataset['3t']; state.s3[k] = !state.s3[k]; c.classList.toggle('on', state.s3[k]); g3.setSettings({ axes: state.s3.axes, grid: state.s3.axes && state.s3.grid, nums: state.s3.axes && state.s3.nums, labels: state.s3.axes && state.s3.labels }); saveSoon(); });
  } else {
    el.innerHTML = `<div class="seg big"><button data-a="small" class="${s.projector ? '' : 'on'}">A</button><button data-a="large" class="${s.projector ? 'on' : ''}" style="font-size:19px">A</button></div>
      ${chk('reverse', s.reverse, 'Reverse contrast')}
      <div class="sep"></div>
      <div class="gridrow"><div>${chk('grid', s.grid, 'Grid')}<div class="gt"><button data-gt="cart" class="${s.polar ? '' : 'on'}" title="Cartesian grid" aria-label="Cartesian grid"><svg width="22" height="22"><circle cx="11" cy="11" r="10" fill="#fff" stroke="#666"/><path d="M4 7.5h14M4 11h14M4 14.5h14M7.5 4v14M11 4v14M14.5 4v14" stroke="#666"/></svg></button><button data-gt="polar" class="${s.polar ? 'on' : ''}" title="Polar grid" aria-label="Polar grid"><svg width="22" height="22"><circle cx="11" cy="11" r="10" fill="#fff" stroke="#666"/><circle cx="11" cy="11" r="6" fill="none" stroke="#666"/><circle cx="11" cy="11" r="2.5" fill="none" stroke="#666"/><path d="M1 11h20M11 1v20M4 4l14 14M18 4L4 18" stroke="#666"/></svg></button></div></div>
      <div>${chk('nums', s.nums, 'Axis Numbers')}${chk('minor', s.minor, 'Minor Gridlines')}</div></div>
      ${chk('arrows', s.arrows, 'Arrows')}
      <div class="sep"></div>
      <div class="axrow">${chk('xaxis', s.xaxis, 'X-Axis')}<label class="fl"><span>Label</span><input data-l="xlabel" placeholder='e.g. "x"' value="${esc(s.xlabel)}"></label></div>
      <div class="axrow2"><span class="rng"><input data-w="xmin" aria-label="x minimum"><span>≤ <i>x</i> ≤</span><input data-w="xmax" aria-label="x maximum"></span><label>Step: <input data-l="xstep" value="${esc(s.xstep)}"></label></div>
      <div class="axrow">${chk('yaxis', s.yaxis, 'Y-Axis')}<label class="fl"><span>Label</span><input data-l="ylabel" placeholder='e.g. "y"' value="${esc(s.ylabel)}"></label></div>
      <div class="axrow2"><span class="rng"><input data-w="ymin" aria-label="y minimum"><span>≤ <i>y</i> ≤</span><input data-w="ymax" aria-label="y maximum"></span><label>Step: <input data-l="ystep" value="${esc(s.ystep)}"></label></div>
      <div class="sep"></div>${toggleHTML('complex', s.complex, 'Complex Mode')}
      <div class="sep"></div><div class="seg"><button data-a="rad" class="${s.deg ? '' : 'on'}">Radians</button><button data-a="deg" class="${s.deg ? 'on' : ''}">Degrees</button></div>
      <div class="sep"></div><div class="qrow"><span>Graphics</span><div class="seg"><button data-a="qfast" class="${s.quality === 'fast' ? 'on' : ''}" title="Faster drawing, slightly coarser curves">Fast</button><button data-a="qhigh" class="${s.quality !== 'fast' ? 'on' : ''}" title="Smooth curves and sharper surfaces">High quality</button></div></div>`;
    el.querySelectorAll('[data-gt]').forEach(b => b.onclick = () => { s.polar = b.dataset.gt === 'polar'; buildSettings(); requestDraw(); saveSoon(); });
    el.querySelectorAll('[data-a=small],[data-a=large]').forEach(b => b.onclick = () => { s.projector = b.dataset.a === 'large'; buildSettings(); requestDraw(); saveSoon(); });
    el.querySelectorAll('[data-w]').forEach(inp => {
      inp.addEventListener('change', () => {
        const v = evalConst(inp.value); if (!isFinite(v)) return syncWindowInputs(true);
        let x0 = mx(0), x1 = mx(W), y0 = my(H), y1 = my(0);
        ({ xmin: () => x0 = v, xmax: () => x1 = v, ymin: () => y0 = v, ymax: () => y1 = v })[inp.dataset.w]();
        if (x1 <= x0 || y1 <= y0) return syncWindowInputs(true);
        V.kx = W / (x1 - x0); V.ky = H / (y1 - y0); V.cx = (x0 + x1) / 2; V.cy = (y0 + y1) / 2; requestDraw(); saveSoon();
      });
      inp.addEventListener('keydown', e => { if (e.key === 'Enter') inp.blur(); });
    });
    el.querySelectorAll('[data-l]').forEach(c => c.oninput = () => { s[c.dataset.l] = c.value; requestDraw(); saveSoon(); });
    syncWindowInputs(true);
  }
  el.querySelectorAll('[data-s]').forEach(c => c.onchange = () => { s[c.dataset.s] = c.checked; document.body.classList.toggle('reverse', s.reverse); requestDraw(); saveSoon(); });
  el.querySelectorAll('[data-st]').forEach(c => c.onclick = () => { const k = c.dataset.st; s[k] = !s[k]; c.classList.toggle('on', s[k]); refresh(); });
  el.querySelectorAll('[data-a=rad],[data-a=deg]').forEach(b => b.onclick = () => { s.deg = b.dataset.a === 'deg'; buildSettings(); refresh(); });
  el.querySelectorAll('[data-a=qfast],[data-a=qhigh]').forEach(b => b.onclick = () => { s.quality = b.dataset.a === 'qfast' ? 'fast' : 'high'; buildSettings(); requestDraw(); saveSoon(); });
}
function syncWindowInputs(force) {
  const el = $('#settings'); if (el.hidden || state.mode === '3d') return;
  const vals = { xmin: mx(0), xmax: mx(W), ymin: my(H), ymax: my(0) };
  el.querySelectorAll('[data-w]').forEach(i => { if (force || document.activeElement !== i) i.value = fmtC(vals[i.dataset.w]); });
}
function applyMode() {
  const is3 = state.mode === '3d';
  document.body.classList.toggle('m3d', is3);
  $('#m2').classList.toggle('on', !is3); $('#m3').classList.toggle('on', is3);
  cv.hidden = is3; g3wrap.hidden = !is3;
  if (is3) { ensure3D(); g3.setSettings(state.s3); }
  document.body.classList.toggle('reverse', state.set.reverse);
  if (!keypad.hidden) renderKeypad();
}
function setMode(m) { if (state.mode === m) return; state.mode = m; closePopups(); applyMode(); trace = null; refresh(); commit(); }
$('#m2').onclick = () => setMode('2d'); $('#m3').onclick = () => setMode('3d');

const EXAMPLES = [
  { name: 'Blank graph', rows: [] },
  { name: 'Parabola with sliders', rows: ['y=a\\left(x-h\\right)^2+k', 'a=1', 'h=2', 'k=-3'] },
  { name: 'Taylor series (nth derivatives)', rows: ['f\\left(x\\right)=\\sin\\left(x\\right)', 'T\\left(x\\right)=\\sum_{n=0}^{N}\\frac{f^{\\left(n\\right)}\\left(a\\right)}{n!}\\left(x-a\\right)^n', 'N=5', 'a=0', 'y=f^{\\left(m\\right)}\\left(x\\right)', 'm=2'] },
  { name: 'Calculus: derivatives, integrals, limits', rows: ['g\\left(x\\right)=x^3\\sin\\left(x\\right)', '\\frac{d}{dx}g\\left(x\\right)', '\\int_{ }^{ }x^2e^xdx', '\\lim_{x\\to\\infty}\\left(1+\\frac{1}{x}\\right)^x', '\\sum_{n=1}^{\\infty}\\frac{1}{n^2}', '\\int_{-\\infty}^{\\infty}e^{-x^2}dx', '\\operatorname{simplify}\\left(\\frac{x^2-1}{x-1}\\right)'] },
  { name: 'Complex numbers', rows: ['\\sqrt{-4}', '\\left(2+3i\\right)\\left(1-i\\right)', 'e^{i\\pi}', 'f\\left(z\\right)=\\frac{z^2-1}{z^2+1}', 'y=\\sqrt{x}'] },
  { name: 'Linear algebra', rows: ['A=\\left[\\left[2,1\\right],\\left[1,3\\right]\\right]', '\\operatorname{transform}\\left(A\\right)', '\\operatorname{det}\\left(A\\right)', '\\operatorname{eigenvalues}\\left(A\\right)', 'A^{-1}', 'v=\\left(1,2\\right)', '\\operatorname{vector}\\left(\\left(0,0\\right),Av\\right)'] },
  { name: 'Table + regression', table: true },
  { name: 'Polar & parametric', rows: ['r=4\\cos\\left(n\\theta\\right)', 'n=3', '\\left(4\\sin\\left(6\\pi t\\right),4\\sin\\left(4\\pi t\\right)\\right)'] },
  { name: '3D: surfaces & vectors', mode: '3d', rows: ['z=\\sin\\left(x\\right)\\cos\\left(y\\right)', 'x^2+y^2+z^2=9', '\\operatorname{vector}\\left(\\left(0,0,0\\right),\\left(3,2,4\\right)\\right)', '\\left(\\cos\\left(4\\pi t\\right),\\sin\\left(4\\pi t\\right),6t-3\\right)'] },
  { name: '3D: complex functions', mode: '3d', rows: ['f\\left(z\\right)=\\frac{z^3-1}{z}'] },
  { name: '3D: spherical & cylindrical', mode: '3d', rows: ['\\rho=2+\\frac{1}{2}\\sin\\left(4\\theta\\right)\\sin\\left(3\\phi\\right)', 'r=1+\\frac{\\cos\\left(3z\\right)}{3}', 'x+y+2z=6'] },
  { name: 'Recursive functions', view: [-2, 30, -15, 125], rows: ['"A function can call itself. Type its base cases in the small boxes under it (f(0) = 1), or put them inside { } like C(n) below. Functions of n are drawn as stem plots: here the Collatz stopping times C(n). g(x) is factorial extended to every x by a range base case, g(x ≤ 0) = 1. The other curve is the recursive blancmange (Takagi) curve; raise N for more detail.', { l: 'f\\left(n\\right)=n\\cdot f\\left(n-1\\right)', base: [{ a: '0', v: '1' }], hidden: true }, 'f\\left(10\\right)', { l: 'F\\left(n\\right)=F\\left(n-1\\right)+F\\left(n-2\\right)', base: [{ a: '0', v: '0' }, { a: '1', v: '1' }], hidden: true }, 'F\\left(50\\right)', 'C\\left(n\\right)=\\left\\{n=1:0,\\operatorname{mod}\\left(n,2\\right)=0:1+C\\left(\\frac{n}{2}\\right),1+C\\left(3n+1\\right)\\right\\}', { l: 'g\\left(x\\right)=x\\cdot g\\left(x-1\\right)', base: [{ a: 'x≤0', v: '1' }], hidden: true }, 'T\\left(x,k\\right)=\\left\\{k\\le0:0,\\left|x-\\operatorname{round}\\left(x\\right)\\right|+\\frac{T\\left(2x,k-1\\right)}{2}\\right\\}', 'y=40T\\left(\\frac{x}{8},N\\right)', 'N=6'] },
  { name: 'Signals: Fourier transform', view: [-12, 12, -1.2, 2.8], rows: ['"A rectangular pulse of width w and its Fourier transform X(ω) (a sinc). Drag w: a narrower pulse has a wider spectrum.', 'x\\left(t\\right)=\\operatorname{rect}\\left(\\frac{t}{w}\\right)', 'w=2', 'X\\left(\\omega\\right)=\\operatorname{fourier}\\left(x,\\omega\\right)', '\\operatorname{fourier}\\left(x,0\\right)'] },
  { name: 'Signals: Laplace transform & s-plane', rows: ['"F(s) is found exactly and drawn over the s-plane by domain colouring: poles are where every colour meets. Try the 3D view to see |F(s)| spike at the poles.', { l: 'f\\left(t\\right)=e^{-at}\\sin\\left(bt\\right)u\\left(t\\right)', hidden: true }, 'a=1', 'b=3', 'F\\left(s\\right)=\\operatorname{laplace}\\left(f,s\\right)', '\\operatorname{polezero}\\left(F\\right)'] },
  { name: 'Signals: poles, zeros & Bode plot', view: [-2, 4, -40, 30], rows: ['"Bode plot of H(s) with a log frequency axis: x = log₁₀ω. Solid: gain in dB. Dashed: phase in degrees ÷ 10. Move the zero and the damping.', { l: 'H\\left(s\\right)=\\frac{100\\left(s+c\\right)}{s^2+2\\zeta\\omega_n s+\\omega_n^2}', hidden: true }, 'c=1', '\\zeta=0.2', '\\omega_n=10', 'y=\\operatorname{bodemag}\\left(H,10^x\\right)', { l: 'y=\\frac{\\operatorname{bodephase}\\left(H,10^x\\right)}{10}', ls: 'dashed' }, { l: '\\operatorname{polezero}\\left(H\\right)', hidden: true }, { l: '\\operatorname{nyquist}\\left(H\\right)', hidden: true }] },
  { name: 'Signals: phasors', view: [-6, 14, -4.5, 4.5], rows: ['"Phasors V and I rotate at ω₀; their real parts are the sinusoids v(t) and i(t). Press play on t₀.', { l: 'V=3\\operatorname{cis}\\left(0.6\\right)', color: '#c74440' }, { l: 'I=2\\operatorname{cis}\\left(-0.5\\right)', color: '#2d70b3' }, '\\omega_0=1', 't_0=0', { l: '\\operatorname{phasor}\\left(V\\operatorname{cis}\\left(\\omega_0t_0\\right)\\right)', color: '#c74440' }, { l: '\\operatorname{phasor}\\left(I\\operatorname{cis}\\left(\\omega_0t_0\\right)\\right)', color: '#2d70b3' }, { l: 'y=\\operatorname{real}\\left(V\\operatorname{cis}\\left(\\omega_0x\\right)\\right)\\left\\{x>0\\right\\}', color: '#c74440' }, { l: 'y=\\operatorname{real}\\left(I\\operatorname{cis}\\left(\\omega_0x\\right)\\right)\\left\\{x>0\\right\\}', color: '#2d70b3' }, '\\left(t_0,\\operatorname{real}\\left(V\\operatorname{cis}\\left(\\omega_0t_0\\right)\\right)\\right)', '\\left|V\\right|\\left|I\\right|\\cos\\left(\\arg\\left(V\\right)-\\arg\\left(I\\right)\\right)'] },
  { name: 'Signals: complex frequency e^{st}', view: [-1, 12, -4, 4], rows: ['"s = σ + jω: σ sets the growth or decay, ω the oscillation. The signal stays inside the dashed envelope ±e^(σt). The point is s₀ in the s-plane.', '\\sigma=-0.25', '\\omega_0=3', { l: 's_0=\\sigma+j\\omega_0', label: true, color: '#fa7e19' }, 'y=\\operatorname{real}\\left(e^{s_0x}\\right)', { l: 'y=\\left[1,-1\\right]e^{\\sigma x}', ls: 'dashed' }] },
  { name: 'Signals: discrete-time & DFT', view: [-3, 20, -1.5, 5], rows: ['"x(n) is drawn as a stem plot. The DFT of 16 samples is computed with an FFT.', 'x\\left(n\\right)=0.8^nu\\left(n\\right)', 'L=x\\left(\\left[0...15\\right]\\right)', 'X=\\operatorname{fft}\\left(L\\right)', { l: '\\left(\\left[0...15\\right],\\left|X\\right|\\right)', stems: true }] },
  { name: 'Signals: convolution', view: [-3, 6, -0.8, 1.6], rows: ['"y = x * h for a pulse through an RC low-pass filter, h(t) = (1/R)·e^(−t/R)·u(t), with R standing for RC.', 'x\\left(t\\right)=\\operatorname{rect}\\left(t-\\frac{1}{2}\\right)', 'h\\left(t\\right)=\\frac{1}{R}e^{-\\frac{t}{R}}u\\left(t\\right)', 'R=0.5', 'y\\left(t\\right)=\\operatorname{conv}\\left(x,h,t\\right)'] },
  { name: 'Signals: Fourier series', view: [-7, 7, -1.8, 1.8], rows: ['"Partial sums of the Fourier series of a square wave. Raise N to watch the Gibbs overshoot stay.', { l: 'y=\\operatorname{square}\\left(x\\right)', ls: 'dashed' }, 'y=\\frac{4}{\\pi}\\sum_{k=1}^{N}\\frac{\\sin\\left(\\left(2k-1\\right)x\\right)}{2k-1}', 'N=5'] },
];
function loadExample(ex) {
  state.rows.forEach(r => r.playing = false); colorIdx = 0;
  state.rows = (ex.rows || []).map(t => typeof t === 'string' ? (t.startsWith('"') ? newNote(t.slice(1)) : newExpr(t)) : newExpr(t.l, (({ l, ...o }) => o)(t)));
  if (ex.table) state.rows = [newTable([{ latex: 'x_1', cells: ['1', '2', '3', '4', '5', '6'], ...colStyle() }, { latex: 'y_1', cells: ['2.3', '4.1', '5.8', '8.4', '9.7', '12.2'], ...colStyle() }]), newExpr('y_1\\sim mx_1+b'), newExpr('y_1\\sim ae^{kx_1}')];
  const k = defaultK(); V.cx = ex.table ? 4 : 0; V.cy = ex.table ? 6 : 0; V.kx = V.ky = k;
  if (ex.view) { const [a, b, c, d] = ex.view; V.cx = (a + b) / 2; V.cy = (c + d) / 2; V.kx = W / (b - a); V.ky = H / (d - c); }
  selectedId = null; trace = null; state.mode = ex.mode || (ex.rows && !ex.rows.length ? state.mode : '2d');
  titleEl.value = state.title = ex.rows && !ex.rows.length ? 'Untitled Graph' : ex.name;
  applyMode(); if (g3 && state.mode === '3d') { g3.setBounds({ xmin: -5, xmax: 5, ymin: -5, ymax: 5, zmin: -5, zmax: 5 }); g3.resetView(); }
  analyze(); buildList(); requestDraw(); commit(); saveSoon();
}
const menu = $('#menu');
menu.innerHTML = `<button data-m="new">New blank graph</button><button data-m="open">Open graph file… <span class="kb">Ctrl+O</span></button><button data-m="save">Save graph file <span class="kb">Ctrl+S</span></button><hr><h4>Examples</h4>` + EXAMPLES.slice(1).map((e, i) => `<button data-i="${i + 1}">${esc(e.name)}</button>`).join('');
menu.querySelectorAll('button').forEach(b => b.onclick = () => { menu.hidden = true; if (b.dataset.i) loadExample(EXAMPLES[+b.dataset.i]); else if (b.dataset.m === 'new') loadExample(EXAMPLES[0]); else if (b.dataset.m === 'open') $('#fileIn').click(); else saveFile(); });
$('#menuBtn').onclick = () => { menu.hidden = !menu.hidden; };
$('#help').innerHTML = `<h3>Quick reference</h3>
<b>Typing</b><p>^ exponent · / fraction · sqrt √ · pi π · theta θ · inf ∞ · -&gt; →<br>int ∫ (leave bounds empty for an indefinite integral) · sum Σ · prod Π<br>lim, then _ and x-&gt;a (or x-&gt;∞, x-&gt;0^+) · d/dx · f'(x) · f^(n)(x) · d^n/dx^n<br>[1...10] lists · [[1,2],[3,4]] matrices · {x&lt;0: −x, x} piecewise<br>y₁ ~ mx₁ + b regression · " starts a note</p>
<b>Results</b><p>Answers are exact whenever possible (sums, integrals, limits, derivatives at a point): click the a/b circle beside a number to switch decimal, fraction and exact form. Derivatives, indefinite integrals and simplify/expand/factor show their formula. Letters you have not defined give an answer in terms of them, e.g. f(a+b), and sliders are still offered.</p>
<b>Complex</b><p>Complex Mode (wrench) gives sqrt(−4) = 2i. A function of z, like f(z)=z²−1, is drawn by domain colouring; pick Phase, |f|, Re, Im or Grid map under it. Shift-click the graph to read f(z).</p>
<b>Signals &amp; systems</b><p>u(t) step, rect, tri, sinc, ramp, square, sawtooth, triangle · j = √−1, cis(θ), phasor(V) · x(t)=… plots a signal, x(n)=… a stem plot · fourier(x, ω), ifourier(X, t), conv(f, g, t), fft(L), ifft(L) · laplace(f, s) gives F(s) exactly when it can; F(s) is drawn over the s-plane (and in 3D) · polezero(H), poles(H), zeros(H), bodemag(H, ω) in dB, bodephase(H, ω) in degrees (use 10^x for a log axis), nyquist(H). The first argument is a function name or an expression in t (or s).</p>
<b>Vectors, lines &amp; planes</b><p>Points are vectors: a = (1,2,3); tick Arrow to draw one from the origin. a + b, 2a, a·b (dot), a×b or cross(a,b), norm(a), Fa for a matrix F. Line in vector form: p + t·d (t from −10 to 10; edit the range under the row). Plane: p + u·a + v·b, or in normal form ((x,y,z) − p)·n = 0.</p>
<b>Recursion</b><p>A function may call itself (or another function that calls it back): type f(n) = n·f(n−1) and fill in the base case box that appears under it, f(0) = 1 (+ adds more, e.g. F(0) = 0, F(1) = 1). To graph against x, give the base case as a range: f(x) = x·f(x−1) with f(x≤0) = 1 is defined for every x, so it draws a curve. Type ≤ as &lt;=. A base case can also go inside the definition: f(n) = {n=0: 1, n·f(n−1)}. Results are remembered, so F(n) = {n≤1: n, F(n−1)+F(n−2)} is fast even for F(1000). Functions of n or k are drawn as stem plots; functions of x as curves.</p>
<b>Linear algebra</b><p>det, inv, A^T, rref, trace, rank, eigenvalues, dot, cross, norm, proj, vector(P,Q), transform(A)</p>
<b>3D</b><p>Switch with 2D/3D at the top. Complex functions such as f(z)=z²−1 are drawn over the Re/Im plane, height |f| (or Re f, Im f, arg f) and coloured by phase. z=f(x,y), implicit F(x,y,z)=0, (x(t),y(t),z(t)), (x(u,v),y(u,v),z(u,v)), ρ=f(θ,φ), r=f(θ,z), z=f(r,θ). Drag to rotate, shift-drag to pan.</p>
<b>Editing</b><p>Select text and type ( or ) to wrap it · Enter new row · ↑↓ move rows · drag the number to reorder · gear = edit list · Ctrl+Z/Y · Ctrl+S/O</p>`;
$('#helpBtn').onclick = () => { const h = $('#help'); h.hidden = !h.hidden; };

/* ======================= boot ======================= */
if (!load()) state.rows = [newExpr()];
titleEl.value = state.title;
applyMode(); analyze(); buildList(); resize(); commit();
if (state.rows.length === 1 && !state.rows[0].latex) setTimeout(() => focusRow(state.rows[0]), 60);
window.__gc = { state, results: () => results, items: () => items, refresh, V, E, loadExample, EXAMPLES, setMode, g3: () => g3 };
}
