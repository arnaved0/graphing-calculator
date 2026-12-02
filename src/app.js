{
'use strict';
const E = window.GEngine, MQ = MathQuill.getInterface(2);
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const COLORS = ['#c74440', '#2d70b3', '#388c46', '#6042a6', '#fa7e19', '#000000'];
const MORE_COLORS = ['#e05ba0', '#7c5a3c', '#19a3b3', '#b5b53a', '#7b7b7b', '#d1342b'];
const isArr = Array.isArray;

/* ======================= state ======================= */
let uid = 1, colorIdx = 0;
const state = { rows: [], view: { cx: 0, cy: 0, kx: 0, ky: 0 }, title: 'Untitled Graph',
  set: { grid: true, minor: true, nums: true, xaxis: true, yaxis: true, xlabel: '', ylabel: '', deg: false, projector: false } };
const V = state.view;
const nextColor = () => COLORS[colorIdx++ % COLORS.length];
function newExpr(latex = '', extra = {}) { return { id: uid++, type: 'expr', latex, color: nextColor(), hidden: false, ls: 'solid', lw: 2.5, op: 0.4, ps: 'point', psz: 9, label: false, ltext: '', smin: -10, smax: 10, sstep: '', tmin: null, tmax: null, ...extra }; }
function newNote(text = '') { return { id: uid++, type: 'note', text }; }
function newTable(cols) {
  return { id: uid++, type: 'table', cols: cols || [{ latex: 'x_1', cells: [] }, { latex: 'y_1', cells: [] }].map(c => ({ ...c, color: nextColor(), hidden: false, ps: 'point', psz: 9, lines: false, ls: 'solid', lw: 2.5 })) };
}
let results = new Map(), items = [], selectedId = null;

/* ======================= analysis ======================= */
function engineRows() {
  return state.rows.map(r => r.type === 'table' ? { id: r.id, type: 'table', cols: r.cols.map(c => ({ latex: c.latex, cells: c.cells })) } : r.type === 'note' ? { id: r.id, type: 'note' } : { id: r.id, type: 'expr', latex: r.latex });
}
function analyze() {
  E.ANG = state.set.deg ? Math.PI / 180 : 1;
  const out = E.analyze(engineRows());
  results = out.results; items = out.items;
  const byId = new Map(state.rows.map(r => [r.id, r]));
  for (const it of items) it.row = byId.get(it.id);
}

/* ======================= canvas / view ======================= */
const cv = $('#cv'), ctx = cv.getContext('2d'), gwrap = $('#gwrap');
let W = 1, H = 1, dpr = 1;
const sx = x => W / 2 + (x - V.cx) * V.kx, sy = y => H / 2 - (y - V.cy) * V.ky;
const mx = px => V.cx + (px - W / 2) / V.kx, my = py => V.cy - (py - H / 2) / V.ky;
const CL = v => v > 1e6 ? 1e6 : v < -1e6 ? -1e6 : v;
const defaultK = () => Math.max(W, 1) / (W > 600 ? 24 : 16);
function resize() {
  const r = gwrap.getBoundingClientRect(); dpr = window.devicePixelRatio || 1;
  W = Math.max(1, r.width); H = Math.max(1, r.height);
  cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
  if (!V.kx) { V.kx = V.ky = defaultK(); }
  requestDraw();
}
new ResizeObserver(resize).observe(gwrap);
let drawPending = false;
function requestDraw() { if (!drawPending) { drawPending = true; requestAnimationFrame(() => { drawPending = false; draw(); }); } }
const isDefaultView = () => Math.abs(V.cx) < 1e-9 && Math.abs(V.cy) < 1e-9 && Math.abs(V.kx / defaultK() - 1) < 1e-6 && Math.abs(V.ky / V.kx - 1) < 1e-9;

function steps(k) {
  const raw = (state.set.projector ? 110 : 85) / k, p = Math.pow(10, Math.floor(Math.log10(raw)));
  for (const m of [1, 2, 5, 10]) if (m * p >= raw * 0.999) return { major: m * p, minor: m * p / (m === 2 ? 4 : 5) };
  return { major: 10 * p, minor: 2 * p };
}
function labelParts(v, major) {
  const a = Math.abs(v);
  if (a < major * 1e-6) return { t: '0' };
  if (a >= 1e6 || a < 1e-4) { const e = Math.floor(Math.log10(a) + 1e-9); const m = +(v / Math.pow(10, e)).toPrecision(6); return { t: (m === 1 ? '' : m === -1 ? '−' : String(m).replace('-', '−') + '×') + '10', sup: String(e).replace('-', '−') }; }
  const d = Math.max(0, -Math.floor(Math.log10(major) + 1e-9));
  return { t: Number(v.toFixed(d)).toString().replace('-', '−') };
}
const FS = () => state.set.projector ? 17 : 13;
function drawLabel(lp, x, y, align, base) {
  const fs = FS();
  ctx.font = `${fs}px Arial`; const w1 = ctx.measureText(lp.t).width;
  ctx.font = `${fs - 3}px Arial`; const w2 = lp.sup ? ctx.measureText(lp.sup).width : 0;
  const tw = w1 + w2; const x0 = align === 'center' ? x - tw / 2 : align === 'right' ? x - tw : x;
  ctx.textAlign = 'left'; ctx.textBaseline = base; ctx.lineWidth = 4; ctx.lineJoin = 'round'; ctx.strokeStyle = '#fff'; ctx.fillStyle = '#000';
  ctx.font = `${fs}px Arial`; ctx.strokeText(lp.t, x0, y); ctx.fillText(lp.t, x0, y);
  if (lp.sup) { ctx.font = `${fs - 3}px Arial`; const yy = base === 'top' ? y - 3 : y - 7; ctx.strokeText(lp.sup, x0 + w1, yy); ctx.fillText(lp.sup, x0 + w1, yy); }
}
function drawGrid() {
  const st = state.set, X = steps(V.kx), Y = steps(V.ky);
  const x0 = mx(0), x1 = mx(W), y0 = my(H), y1 = my(0);
  ctx.lineWidth = 1;
  const lines = (step, col) => {
    ctx.strokeStyle = col; ctx.beginPath();
    for (let k = Math.ceil(x0 / step.x); k * step.x <= x1; k++) { const p = Math.round(sx(k * step.x)) + .5; ctx.moveTo(p, 0); ctx.lineTo(p, H); }
    for (let k = Math.ceil(y0 / step.y); k * step.y <= y1; k++) { const p = Math.round(sy(k * step.y)) + .5; ctx.moveTo(0, p); ctx.lineTo(W, p); }
    ctx.stroke();
  };
  if (st.grid) {
    if (st.minor) lines({ x: X.minor, y: Y.minor }, 'rgba(0,0,0,0.06)');
    lines({ x: X.major, y: Y.major }, 'rgba(0,0,0,0.17)');
  }
  const AX = sx(0), AY = sy(0);
  ctx.strokeStyle = 'rgba(0,0,0,0.9)'; ctx.lineWidth = state.set.projector ? 2.5 : 1.5; ctx.beginPath();
  if (st.yaxis && AX >= 0 && AX <= W) { ctx.moveTo(Math.round(AX) + .5, 0); ctx.lineTo(Math.round(AX) + .5, H); }
  if (st.xaxis && AY >= 0 && AY <= H) { ctx.moveTo(0, Math.round(AY) + .5); ctx.lineTo(W, Math.round(AY) + .5); }
  ctx.stroke();
  if (st.nums) {
    if (st.xaxis) {
      let ly = AY + 4, base = 'top'; if (AY < 0) ly = 4; else if (AY > H - 22) { ly = H - 4; base = 'bottom'; }
      for (let k = Math.ceil(x0 / X.major); k * X.major <= x1; k++) { if (k === 0) continue; const v = k * X.major, P = sx(v); if (P < 14 || P > W - 14) continue; drawLabel(labelParts(v, X.major), P, ly, 'center', base); }
    }
    if (st.yaxis) {
      let lx = AX - 6, al = 'right'; if (AX < 44) { lx = 6; al = 'left'; } else if (AX > W) { lx = W - 56; al = 'right'; }
      for (let k = Math.ceil(y0 / Y.major); k * Y.major <= y1; k++) { if (k === 0) continue; const v = k * Y.major, P = sy(v); if (P < 10 || P > H - 10) continue; drawLabel(labelParts(v, Y.major), lx, P, al, 'middle'); }
    }
    if (st.xaxis && st.yaxis && AX >= 0 && AX <= W && AY >= 0 && AY <= H) drawLabel({ t: '0' }, AX - 6, AY + 4, 'right', 'top');
  }
  ctx.font = `italic ${FS() + 3}px "Times New Roman"`; ctx.fillStyle = '#000'; ctx.strokeStyle = '#fff'; ctx.lineWidth = 4;
  if (st.xlabel && st.xaxis) { ctx.textAlign = 'right'; ctx.textBaseline = 'bottom'; const y = Math.min(H - 6, Math.max(20, AY - 6)); ctx.strokeText(st.xlabel, W - 60, y); ctx.fillText(st.xlabel, W - 60, y); }
  if (st.ylabel && st.yaxis) { ctx.textAlign = 'left'; ctx.textBaseline = 'top'; const x = Math.min(W - 80, Math.max(6, AX + 8)); ctx.strokeText(st.ylabel, x, 8); ctx.fillText(st.ylabel, x, 8); }
}

/* ---------- sampling ---------- */
function sampleExplicit(f, u0, u1, n, k) {
  const out = []; let cur = null, pu = NaN, pv = NaN;
  const du = (u1 - u0) / n;
  const finish = () => { if (cur && cur.length >= 2) out.push(cur); cur = null; };
  for (let i = 0; i <= n; i++) {
    const u = u0 + i * du; let v = f(u); const ok = Number.isFinite(v);
    if (!ok) {
      if (cur && Number.isFinite(pv)) { let a = pu, b = u, fa = pv; for (let j = 0; j < 30; j++) { const m = (a + b) / 2, fm = f(m); if (Number.isFinite(fm)) { a = m; fa = fm; } else b = m; } cur.push(a, fa); }
      finish(); pu = u; pv = v; continue;
    }
    if (!cur) {
      cur = [];
      if (i > 0 && !Number.isFinite(pv)) { let a = pu, b = u, fb = v; for (let j = 0; j < 30; j++) { const m = (a + b) / 2, fm = f(m); if (Number.isFinite(fm)) { b = m; fb = fm; } else a = m; } cur.push(b, fb); }
    } else if (Math.abs(v - pv) * k > 4) {
      let a = pu, b = u, fa = pv, fb = v, brk = false;
      for (let j = 0; j < 44; j++) { const m = (a + b) / 2, fm = f(m); if (!Number.isFinite(fm)) { brk = true; break; } if (Math.abs(fm - fa) > Math.abs(fb - fm)) { b = m; fb = fm; } else { a = m; fa = fm; } }
      if (brk || Math.abs(fb - fa) * k > 2) { cur.push(a, fa); finish(); cur = [b, fb]; }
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
  if (it.type === 'tablecol') { const c = it.row.cols[it.col]; return { color: c.color, hidden: c.hidden, ls: c.ls, lw: c.lw, ps: c.ps, psz: c.psz, lines: c.lines, op: 0.4 }; }
  const r = it.row; return { color: r.color, hidden: r.hidden, ls: r.ls, lw: r.lw, op: r.op, ps: r.ps, psz: r.psz, label: r.label, ltext: r.ltext };
}
const visible = it => !styleOf(it).hidden;
function hexA(hex, a) { const n = parseInt(hex.slice(1), 16); return `rgba(${n >> 16 & 255},${n >> 8 & 255},${n & 255},${a})`; }
function dashFor(ls, lw) { return ls === 'dashed' ? [lw * 3.6, lw * 2.8] : ls === 'dotted' ? [0.1, lw * 2.4] : []; }

/* ---------- draw ---------- */
let trace = null, pois = [], hoverPoi = null, pinnedPoi = null;
const off = document.createElement('canvas'), offc = off.getContext('2d');
function draw() {
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, W, H);
  drawGrid();
  const vis = items.filter(visible);
  const x0 = mx(0), x1 = mx(W), y0 = my(H), y1 = my(0);
  const PJ = state.set.projector ? 1.6 : 1;
  for (const it of vis) {
    it.paths = null; it.segs = null;
    try {
      if (it.type === 'fx') it.paths = sampleExplicit(it.f, x0, x1, Math.ceil(W * 1.2), V.ky).map(p => { for (let i = 0; i < p.length; i += 2) { p[i] = sx(p[i]); p[i + 1] = CL(sy(p[i + 1])); } return p; });
      else if (it.type === 'fy') it.paths = sampleExplicit(it.f, y0, y1, Math.ceil(H * 1.2), V.kx).map(p => { for (let i = 0; i < p.length; i += 2) { const u = p[i]; p[i] = CL(sx(p[i + 1])); p[i + 1] = sy(u); } return p; });
      else if (it.type === 'param' || it.type === 'polar') {
        const r = it.row, isP = it.type === 'polar';
        const t0 = r.tmin ?? 0, t1 = r.tmax ?? (isP ? 12 * Math.PI : 1);
        const n = isP ? Math.min(20000, Math.max(3000, Math.ceil(Math.abs(t1 - t0) * 300))) : 3000;
        const fx = isP ? th => it.f(th / E.ANG) * Math.cos(th) : it.fx, fy = isP ? th => it.f(th / E.ANG) * Math.sin(th) : it.fy;
        it.paths = sampleCurve(fx, fy, t0, t1, n).map(p => { for (let i = 0; i < p.length; i += 2) { p[i] = CL(sx(p[i])); p[i + 1] = CL(sy(p[i + 1])); } return p; });
      }
      else if (it.type === 'implicit') it.segs = marching(it.g, 4);
      else if (it.type === 'ineq') it.segs = it.bounds.map(b => ({ strict: b.strict, s: marching(b.g, 4) }));
    } catch (e) { it.paths = []; }
  }
  // fills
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
      const cell = 2, w = Math.ceil(W / cell), h = Math.ceil(H / cell);
      off.width = w; off.height = h; const img = offc.createImageData(w, h), d = img.data;
      const n = parseInt(col.slice(1), 16), R = n >> 16 & 255, Gc = n >> 8 & 255, B = n & 255, A = Math.round(255 * st.op * 0.75);
      for (let j = 0; j < h; j++) { const y = my((j + .5) * cell); for (let i = 0; i < w; i++) { if (it.test(mx((i + .5) * cell), y)) { const k = (j * w + i) * 4; d[k] = R; d[k + 1] = Gc; d[k + 2] = B; d[k + 3] = A; } } }
      offc.putImageData(img, 0, 0); ctx.imageSmoothingEnabled = true; ctx.drawImage(off, 0, 0, w * cell, h * cell);
    }
    if (it.type === 'poly') {
      for (const pg of it.polys) {
        if (!pg || !pg.pts || pg.pts.length < 2) continue;
        ctx.beginPath(); pg.pts.forEach((p, i) => i ? ctx.lineTo(sx(p.x), sy(p.y)) : ctx.moveTo(sx(p.x), sy(p.y))); ctx.closePath();
        ctx.fillStyle = hexA(col, st.op * 0.75); ctx.fill();
        ctx.strokeStyle = col; ctx.lineWidth = st.lw * PJ; ctx.setLineDash(dashFor(st.ls, st.lw)); ctx.lineJoin = 'round'; ctx.stroke(); ctx.setLineDash([]);
      }
    }
  }
  // curves
  ctx.lineJoin = 'round'; ctx.lineCap = 'round';
  for (const it of vis) {
    const st = styleOf(it), sel = it.id === selectedId, lw = (st.lw + (sel ? 0.8 : 0)) * PJ;
    ctx.strokeStyle = st.color; ctx.lineWidth = lw;
    const strictFx = (it.type === 'fx' || it.type === 'fy') && (it.op === '<' || it.op === '>');
    if (it.paths) {
      ctx.setLineDash(strictFx ? dashFor('dashed', lw) : dashFor(st.ls, lw));
      ctx.beginPath();
      for (const p of it.paths) { ctx.moveTo(p[0], p[1]); for (let i = 2; i < p.length; i += 2) ctx.lineTo(p[i], p[i + 1]); if (p.length === 2) ctx.lineTo(p[0] + .01, p[1]); }
      ctx.stroke();
    }
    const segList = it.type === 'implicit' ? [{ strict: false, s: it.segs }] : it.type === 'ineq' ? it.segs : [];
    for (const sg of segList) {
      if (!sg.s) continue;
      ctx.setLineDash(sg.strict ? dashFor('dashed', lw) : dashFor(st.ls, lw)); ctx.beginPath();
      const s = sg.s; for (let i = 0; i < s.length; i += 4) { ctx.moveTo(s[i], s[i + 1]); ctx.lineTo(s[i + 2], s[i + 3]); }
      ctx.stroke();
    }
    if (it.type === 'tablecol' && st.lines) {
      ctx.setLineDash(dashFor(st.ls, lw)); ctx.beginPath(); let pen = false;
      for (const p of it.pts) { if (!isFinite(p.x) || !isFinite(p.y)) { pen = false; continue; } const X = sx(p.x), Y = sy(p.y); if (pen) ctx.lineTo(X, Y); else ctx.moveTo(X, Y); pen = true; }
      ctx.stroke();
    }
    ctx.setLineDash([]);
  }
  // points
  for (const it of vis) {
    if (it.type !== 'points' && it.type !== 'tablecol') continue;
    const st = styleOf(it); if (it.type === 'tablecol' && st.ps === 'none') continue;
    const drag = it.dx || it.dy;
    for (const p of it.pts) {
      if (!isFinite(p.x) || !isFinite(p.y)) continue;
      const X = sx(p.x), Y = sy(p.y); if (X < -20 || X > W + 20 || Y < -20 || Y > H + 20) continue;
      drawPoint(X, Y, st, it.id === selectedId, drag);
      if (st.label || (trace && trace.item === it && trace.pt === p)) labelAt(X, Y, st.label && st.ltext ? st.ltext : `(${fmtC(p.x)}, ${fmtC(p.y)})`);
    }
  }
  // points of interest
  pois = computePOIs(vis);
  for (const p of pois) { const X = sx(p.x), Y = sy(p.y); ctx.fillStyle = '#fff'; ctx.beginPath(); ctx.arc(X, Y, 5.5, 0, 7); ctx.fill(); ctx.fillStyle = 'rgba(80,80,80,.85)'; ctx.beginPath(); ctx.arc(X, Y, 4, 0, 7); ctx.fill(); }
  const lp = hoverPoi || pinnedPoi;
  if (lp && pois.some(p => Math.abs(p.x - lp.x) < 1e-9 && Math.abs(p.y - lp.y) < 1e-9)) { const X = sx(lp.x), Y = sy(lp.y); ctx.fillStyle = '#444'; ctx.beginPath(); ctx.arc(X, Y, 5.5, 0, 7); ctx.fill(); labelAt(X, Y, `(${fmtC(lp.x)}, ${fmtC(lp.y)})`); }
  if (trace && items.includes(trace.item) && visible(trace.item) && !trace.pt) {
    const X = sx(trace.x), Y = sy(trace.y), st = styleOf(trace.item);
    ctx.fillStyle = '#fff'; ctx.beginPath(); ctx.arc(X, Y, 7, 0, 7); ctx.fill();
    ctx.fillStyle = st.color; ctx.beginPath(); ctx.arc(X, Y, 5.5, 0, 7); ctx.fill();
    labelAt(X, Y, `(${fmtC(trace.x)}, ${fmtC(trace.y)})`);
  }
  $('#home').hidden = isDefaultView();
  syncWindowInputs();
}
function drawPoint(X, Y, st, sel, drag) {
  const r = (st.psz || 9) / 2 * (state.set.projector ? 1.4 : 1) + (sel ? 1 : 0);
  if (drag) { ctx.fillStyle = hexA(st.color, 0.22); ctx.beginPath(); ctx.arc(X, Y, r + 7, 0, 7); ctx.fill(); }
  ctx.setLineDash([]);
  if (st.ps === 'open') { ctx.fillStyle = '#fff'; ctx.strokeStyle = st.color; ctx.lineWidth = 2.5; ctx.beginPath(); ctx.arc(X, Y, r, 0, 7); ctx.fill(); ctx.stroke(); }
  else if (st.ps === 'cross') { ctx.strokeStyle = st.color; ctx.lineWidth = 3; ctx.lineCap = 'round'; ctx.beginPath(); ctx.moveTo(X - r, Y - r); ctx.lineTo(X + r, Y + r); ctx.moveTo(X + r, Y - r); ctx.lineTo(X - r, Y + r); ctx.stroke(); }
  else { ctx.fillStyle = st.color; ctx.beginPath(); ctx.arc(X, Y, r, 0, 7); ctx.fill(); }
}
function labelAt(X, Y, text) {
  const fs = state.set.projector ? 19 : 15;
  ctx.font = `${fs}px Arial`; const w = ctx.measureText(text).width;
  let lx = X + 10, ly = Y - 12; if (lx + w > W - 56) lx = X - 10 - w; if (ly < 18) ly = Y + 24;
  ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic'; ctx.lineWidth = 4; ctx.lineJoin = 'round'; ctx.strokeStyle = 'rgba(255,255,255,.95)'; ctx.fillStyle = '#000';
  ctx.strokeText(text, lx, ly); ctx.fillText(text, lx, ly);
}
function fmtC(v) {
  if (!isFinite(v)) return 'undefined';
  const a = Math.abs(v); if (a < 1e-10) return '0';
  if (a >= 1e6 || a < 1e-4) return v.toExponential(3).replace(/\.?0+e/, 'e').replace('-', '−');
  const d = Math.max(0, 3 - Math.floor(Math.log10(a)));
  return Number(v.toFixed(d)).toString().replace('-', '−');
}

/* ---------- points of interest ---------- */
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
    for (let i = 0; i < n; i++) { const a = ys[i], b = ys[i + 1]; if (!isFinite(a) || !isFinite(b)) continue; if (a === 0) push(x0 + i * dx, 0); else if (a * b < 0 && smooth(a, b)) { const r = bisect(f, x0 + i * dx, x0 + (i + 1) * dx); if (Math.abs(f(r)) < 1e-6) push(r, 0); } }
    for (let i = 1; i < n; i++) {
      const a = ys[i - 1], b = ys[i], c = ys[i + 1]; if (!isFinite(a) || !isFinite(b) || !isFinite(c)) continue;
      const isMax = b > a && b >= c, isMin = b < a && b <= c; if (!(isMax || isMin) || !smooth(a, b) || !smooth(b, c)) continue;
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

/* ---------- hit testing ---------- */
function distSeg(px, py, x1, y1, x2, y2) { const dx = x2 - x1, dy = y2 - y1, L = dx * dx + dy * dy; let t = L ? ((px - x1) * dx + (py - y1) * dy) / L : 0; t = t < 0 ? 0 : t > 1 ? 1 : t; const qx = x1 + t * dx, qy = y1 + t * dy; return [Math.hypot(px - qx, py - qy), qx, qy]; }
function hitCurve(px, py, tol = 10, only) {
  let best = null;
  for (const it of items) {
    if (!visible(it) || (only && it !== only)) continue;
    const consider = r => { if (r[0] < tol && (!best || r[0] < best.d)) best = { d: r[0], it, qx: r[1], qy: r[2] }; };
    if (it.paths) for (const p of it.paths) for (let i = 0; i + 3 < p.length; i += 2) { const r = distSeg(px, py, p[i], p[i + 1], p[i + 2], p[i + 3]); if (r[0] < tol) consider(r); }
    const segl = it.type === 'implicit' ? [it.segs] : it.type === 'ineq' ? it.segs.map(s => s.s) : [];
    for (const s of segl) { if (!s) continue; for (let i = 0; i < s.length; i += 4) { const r = distSeg(px, py, s[i], s[i + 1], s[i + 2], s[i + 3]); if (r[0] < tol) consider(r); } }
    if (it.type === 'poly') for (const pg of it.polys) { if (!pg || !pg.pts) continue; for (let i = 0; i < pg.pts.length; i++) { const a = pg.pts[i], b = pg.pts[(i + 1) % pg.pts.length]; const r = distSeg(px, py, sx(a.x), sy(a.y), sx(b.x), sy(b.y)); consider(r); } }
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

/* ======================= pointer interaction ======================= */
const ptrs = new Map(); let mode = null, last = null, pinch = null, drag = null;
cv.addEventListener('pointerdown', e => {
  cv.setPointerCapture(e.pointerId);
  const r = cv.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
  ptrs.set(e.pointerId, { x: px, y: py });
  closePopups();
  if (ptrs.size === 2) { const [a, b] = [...ptrs.values()]; pinch = { d: Math.hypot(a.x - b.x, a.y - b.y), mx: (a.x + b.x) / 2, my: (a.y + b.y) / 2 }; mode = 'pinch'; trace = null; return; }
  blurAll();
  const hp = hitPoint(px, py);
  if (hp) {
    select(hp.it.id);
    if (hp.it.dx || hp.it.dy) { mode = 'drag'; drag = hp.it; } else mode = 'none';
    trace = { item: hp.it, x: hp.p.x, y: hp.p.y, pt: hp.p }; requestDraw(); return;
  }
  const poi = hitPoi(px, py);
  if (poi) { pinnedPoi = poi; mode = 'none'; requestDraw(); return; }
  const hc = hitCurve(px, py, e.pointerType === 'touch' ? 18 : 9);
  if (hc) { select(hc.it.id); mode = 'trace'; setTrace(hc.it, px, py, hc.qx, hc.qy); pinnedPoi = null; requestDraw(); return; }
  mode = 'pan'; last = { x: px, y: py }; trace = null; pinnedPoi = null; select(null); requestDraw();
});
cv.addEventListener('pointermove', e => {
  const r = cv.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
  if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, { x: px, y: py });
  if (mode === 'pinch' && ptrs.size === 2) {
    const [a, b] = [...ptrs.values()], d = Math.hypot(a.x - b.x, a.y - b.y), cx = (a.x + b.x) / 2, cy = (a.y + b.y) / 2;
    V.cx -= (cx - pinch.mx) / V.kx; V.cy += (cy - pinch.my) / V.ky; zoomAt(cx, cy, d / pinch.d); pinch = { d, mx: cx, my: cy }; return;
  }
  if (mode === 'pan') { V.cx -= (px - last.x) / V.kx; V.cy += (py - last.y) / V.ky; last = { x: px, y: py }; requestDraw(); saveSoon(); return; }
  if (mode === 'trace' && trace) {
    const it = trace.item;
    if (it.type === 'fx' || it.type === 'fy') setTrace(it, px, py);
    else { const hc = hitCurve(px, py, 80, it); if (hc) setTrace(it, px, py, hc.qx, hc.qy); }
    requestDraw(); return;
  }
  if (mode === 'drag' && drag) { dragPoint(drag, mx(px), my(py)); return; }
  if (!ptrs.size) {
    const poi = hitPoi(px, py); if (poi !== hoverPoi) { hoverPoi = poi; requestDraw(); }
    const hp = hitPoint(px, py);
    cv.style.cursor = hp && (hp.it.dx || hp.it.dy) ? 'move' : (poi || hp || hitCurve(px, py, 7)) ? 'pointer' : 'default';
  }
});
const endPtr = e => {
  ptrs.delete(e.pointerId);
  if (ptrs.size < 2 && mode === 'pinch') { mode = ptrs.size ? 'pan' : null; if (ptrs.size) last = [...ptrs.values()][0]; }
  if (!ptrs.size) { if (mode === 'drag') commit(); mode = null; drag = null; }
};
cv.addEventListener('pointerup', endPtr); cv.addEventListener('pointercancel', endPtr);
cv.addEventListener('pointerleave', () => { if (hoverPoi) { hoverPoi = null; requestDraw(); } });
cv.addEventListener('wheel', e => { e.preventDefault(); const r = cv.getBoundingClientRect(), k = e.deltaMode === 1 ? 0.05 : e.deltaMode === 2 ? 1 : 0.0022; zoomAt(e.clientX - r.left, e.clientY - r.top, Math.exp(-e.deltaY * k)); }, { passive: false });
function zoomAt(px, py, f) {
  const x = mx(px), y = my(py);
  V.kx = Math.min(1e13, Math.max(1e-10, V.kx * f)); V.ky = Math.min(1e13, Math.max(1e-10, V.ky * f));
  V.cx = x - (px - W / 2) / V.kx; V.cy = y + (py - H / 2) / V.ky; requestDraw(); saveSoon();
}
let zoomAnim = null;
function animateView(to, ms = 260) {
  const from = { ...V }, t0 = performance.now(); cancelAnimationFrame(zoomAnim);
  const step = now => { const t = Math.min(1, (now - t0) / ms), e = 1 - Math.pow(1 - t, 3);
    V.cx = from.cx + (to.cx - from.cx) * e; V.cy = from.cy + (to.cy - from.cy) * e;
    V.kx = from.kx * Math.pow(to.kx / from.kx, e); V.ky = from.ky * Math.pow(to.ky / from.ky, e);
    requestDraw(); if (t < 1) zoomAnim = requestAnimationFrame(step); else saveSoon(); };
  zoomAnim = requestAnimationFrame(step);
}
$('#zin').onclick = () => animateView({ cx: V.cx, cy: V.cy, kx: V.kx * 1.6, ky: V.ky * 1.6 });
$('#zout').onclick = () => animateView({ cx: V.cx, cy: V.cy, kx: V.kx / 1.6, ky: V.ky / 1.6 });
$('#home').onclick = () => { const k = defaultK(); animateView({ cx: 0, cy: 0, kx: k, ky: k }); };

/* ---------- dragging points ---------- */
function splitTupleLatex(s) {
  s = s.trim(); const m = /^\\left\((.*)\\right\)$/.exec(s); if (!m) return null; const inner = m[1];
  let d = 0;
  for (let i = 0; i < inner.length; i++) {
    if (inner.startsWith('\\left', i)) { d++; i += 4; continue; } if (inner.startsWith('\\right', i)) { d--; i += 5; continue; }
    const c = inner[i]; if (c === '{') d++; else if (c === '}') d--; else if (c === ',' && d === 0) return [inner.slice(0, i), inner.slice(i + 1)];
  }
  return null;
}
function dragPoint(it, x, y) {
  const stx = Math.pow(10, Math.floor(Math.log10(40 / V.kx))), sty = Math.pow(10, Math.floor(Math.log10(40 / V.ky)));
  const rx = Math.round(x / stx) * stx, ry = Math.round(y / sty) * sty;
  const dx = decs(stx), dy = decs(sty), row = it.row;
  let lx = null, ly = null;
  if (it.dx) { if (it.dx.lit) lx = fmtNum(rx, dx); else setVar(it.dx.v, rx, dx); }
  if (it.dy) { if (it.dy.lit) ly = fmtNum(ry, dy); else setVar(it.dy.v, ry, dy); }
  if (lx != null || ly != null) {
    const parts = splitTupleLatex(row.latex);
    if (parts) {
      const res = results.get(row.id);
      const body = res && res.kind === 'vardef' ? row.latex.slice(0, row.latex.indexOf('=') + 1) : '';
      const tup = splitTupleLatex(body ? row.latex.slice(body.length) : row.latex) || parts;
      row.latex = `${body}\\left(${lx ?? tup[0]},${ly ?? tup[1]}\\right)`; setMF(row);
    }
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

/* ======================= expression list ======================= */
const listEl = $('#list');
const AUTO_OPS = [...E.FN_NAMES, 'pdf', 'cdf'].filter(n => n.length > 1).join(' ');
const MQCFG = { spaceBehavesLikeTab: true, leftRightIntoCmdGoes: 'up', restrictMismatchedBrackets: true, sumStartsWithNEquals: true, supSubsRequireOperand: true,
  charsThatBreakOutOfSupSub: '+-=<>', autoSubscriptNumerals: true, autoCommands: 'pi theta tau sqrt sum prod int nthroot alpha beta gamma delta epsilon lambda mu sigma phi omega rho psi', autoOperatorNames: AUTO_OPS, maxDepth: 10 };
let lastMF = null, silent = false;
const ERR_ICON = `<svg width="24" height="22" viewBox="0 0 24 22"><path d="M12 2L1.5 20h21z" fill="#ffe9a8" stroke="#e39b00" stroke-width="1.6" stroke-linejoin="round"/><path d="M12 8v6" stroke="#a86b00" stroke-width="2" stroke-linecap="round"/><circle cx="12" cy="17" r="1.2" fill="#a86b00"/></svg>`;
const PLAY = `<svg width="12" height="12" viewBox="0 0 12 12"><path d="M3 1.5v9l7.5-4.5z" fill="#333"/></svg>`, PAUSE = `<svg width="12" height="12" viewBox="0 0 12 12"><path d="M2.5 1.5h2.5v9H2.5zM7 1.5h2.5v9H7z" fill="#333"/></svg>`;

function buildList() {
  ensureGhost();
  listEl.innerHTML = '';
  for (const r of state.rows) { r.el = makeRow(r); listEl.appendChild(r.el); }
  updateList();
}
function makeRow(r) { return r.type === 'note' ? makeNote(r) : r.type === 'table' ? makeTable(r) : makeExpr(r); }
function gutterHTML() { return `<div class="gut"><span class="idx"></span><button class="ico" aria-label="Show, hide or style"><span class="c"></span></button><span class="gx"></span></div>`; }
function makeExpr(r) {
  const el = document.createElement('div'); el.className = 'row expr'; el.dataset.id = r.id;
  el.innerHTML = `${gutterHTML()}<div class="bd"><div class="mqw"><span class="mq"></span></div><div class="ex"></div></div><button class="del" title="Delete" aria-label="Delete">×</button>`;
  const span = el.querySelector('.mq');
  r.mf = MQ.MathField(span, { ...MQCFG, handlers: {
    edit: () => { if (silent) return; const l = r.mf.latex(); if (l === r.latex) return; r.latex = l; if (r === state.rows[state.rows.length - 1] && l) ensureGhost(true); refresh(true); },
    enter: () => insertAfter(r, newExpr()),
    upOutOf: () => focusSibling(r, -1), downOutOf: () => focusSibling(r, 1),
    deleteOutOf: dir => { if (dir === MQ.L && !r.mf.latex()) deleteRow(r, true); },
  } });
  silent = true; r.mf.latex(r.latex); silent = false;
  span.addEventListener('focusin', () => { el.classList.add('foc'); lastMF = r.mf; select(r.id); });
  span.addEventListener('focusout', () => el.classList.remove('foc'));
  span.addEventListener('keydown', e => {
    if (e.key === '"' && !r.mf.latex()) { e.preventDefault(); e.stopPropagation(); convertToNote(r); }
    else if (e.key === 'Backspace' && !r.mf.latex() && state.rows.indexOf(r) > 0) { e.preventDefault(); e.stopPropagation(); deleteRow(r, true); }
  }, true);
  el.querySelector('.bd').addEventListener('mousedown', e => { if (e.target.closest('.ex')) return; if (e.target.closest('.mq')) return; e.preventDefault(); r.mf.focus(); r.mf.moveToRightEnd(); });
  bindGutter(r, el);
  el.querySelector('.del').onclick = () => deleteRow(r, false);
  return el;
}
function makeNote(r) {
  const el = document.createElement('div'); el.className = 'row note'; el.dataset.id = r.id;
  el.innerHTML = `${gutterHTML()}<div class="bd"><textarea rows="1" placeholder="note" aria-label="Note"></textarea></div><button class="del" title="Delete" aria-label="Delete">×</button>`;
  const ta = el.querySelector('textarea'); ta.value = r.text;
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 'px'; };
  ta.addEventListener('input', () => { r.text = ta.value; fit(); commitSoon(); saveSoon(); });
  ta.addEventListener('keydown', e => {
    if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); insertAfter(r, newExpr()); }
    else if (e.key === 'Backspace' && !ta.value) { e.preventDefault(); deleteRow(r, true); }
    else if (e.key === 'ArrowUp' && ta.selectionStart === 0) { e.preventDefault(); focusSibling(r, -1); }
    else if (e.key === 'ArrowDown' && ta.selectionEnd === ta.value.length) { e.preventDefault(); focusSibling(r, 1); }
  });
  ta.addEventListener('focus', () => { el.classList.add('foc'); select(r.id); });
  ta.addEventListener('blur', () => el.classList.remove('foc'));
  requestAnimationFrame(fit);
  bindGutter(r, el);
  el.querySelector('.del').onclick = () => deleteRow(r, false);
  return el;
}
function makeTable(r) {
  const el = document.createElement('div'); el.className = 'row table'; el.dataset.id = r.id;
  el.innerHTML = `<div class="gut"><span class="idx"></span><span class="ico none"><span class="c"></span></span><svg width="22" height="22" viewBox="0 0 22 22" style="margin-top:7px;color:#888"><rect x="2" y="3" width="18" height="16" rx="1.5" fill="none" stroke="currentColor" stroke-width="1.5"/><path d="M2 8h18M11 3v16" stroke="currentColor" stroke-width="1.5"/></svg></div><div class="bd"><div class="tblwrap"><table class="tbl"></table></div><div class="ex"></div></div><button class="del" title="Delete table" aria-label="Delete table">×</button>`;
  bindGutter(r, el, true);
  el.querySelector('.del').onclick = () => deleteRow(r, false);
  r.el = el; buildTable(r);
  return el;
}
function tableDims(r) { const nrows = Math.max(0, ...r.cols.map(c => { let n = c.cells.length; while (n > 0 && !String(c.cells[n - 1]).trim()) n--; return n; })); return nrows + 1; }
function buildTable(r) {
  const tbl = r.el.querySelector('table'); tbl.innerHTML = '';
  const nr = tableDims(r);
  const cols = [...r.cols, null]; // ghost column
  const thead = document.createElement('tr');
  r.hmf = []; r.cmf = [];
  cols.forEach((c, ci) => {
    const th = document.createElement('th');
    th.innerHTML = `<div class="thd">${ci > 0 && c ? `<button class="ico on" style="--c:${c.color}" aria-label="Column style"><span class="c"></span></button>` : ''}<span class="mq"></span><span class="w" hidden>⚠</span></div>`;
    if (!c) th.style.opacity = '.55';
    thead.appendChild(th);
    const span = th.querySelector('.mq');
    const mf = MQ.MathField(span, { ...MQCFG, handlers: {
      edit: () => { if (silent) return; const l = mf.latex(); if (!c) { if (!l) return; const nc = { latex: l, cells: [], color: nextColor(), hidden: false, ps: 'point', psz: 9, lines: false, ls: 'solid', lw: 2.5 }; r.cols.push(nc); buildTable(r); r.hmf[ci].focus(); r.hmf[ci].moveToRightEnd(); refresh(true); return; } c.latex = l; refresh(true); },
      enter: () => focusCell(r, ci, 0), downOutOf: () => focusCell(r, ci, 0), upOutOf: () => focusSibling(r, -1),
    } });
    silent = true; mf.latex(c ? c.latex : ''); silent = false;
    span.addEventListener('focusin', () => { lastMF = mf; select(r.id); });
    r.hmf[ci] = mf;
    const ico = th.querySelector('.ico');
    if (ico) { ico.onclick = () => { if (ico.dataset.long) { delete ico.dataset.long; return; } c.hidden = !c.hidden; updateRow(r); requestDraw(); commit(); }; bindStyleOpen(ico, () => ({ row: r, col: ci })); }
  });
  tbl.appendChild(thead);
  for (let ri = 0; ri < nr; ri++) {
    const tr = document.createElement('tr'); if (ri === nr - 1) tr.className = 'ghostr';
    cols.forEach((c, ci) => {
      const td = document.createElement('td'); tr.appendChild(td);
      if (!c) return;
      td.innerHTML = '<span class="cell"></span>';
      const span = td.firstChild;
      const mf = MQ.MathField(span, { ...MQCFG, handlers: {
        edit: () => { if (silent) return; c.cells[ri] = mf.latex(); if (ri === nr - 1 && mf.latex()) { const pos = [ci, ri]; buildTable(r); focusCell(r, pos[0], pos[1], true); } refresh(true); },
        enter: () => focusCell(r, ci, ri + 1), downOutOf: () => focusCell(r, ci, ri + 1), upOutOf: () => ri ? focusCell(r, ci, ri - 1) : r.hmf[ci].focus(),
        moveOutOf: (dir) => focusCell(r, ci + (dir === MQ.R ? 1 : -1), ri),
      } });
      silent = true; mf.latex(c.cells[ri] || ''); silent = false;
      span.addEventListener('focusin', () => { lastMF = mf; select(r.id); });
      span.addEventListener('keydown', e => { if (e.key === 'Tab') { e.preventDefault(); e.stopPropagation(); focusCell(r, ci + (e.shiftKey ? -1 : 1), ri); } }, true);
      (r.cmf[ci] = r.cmf[ci] || [])[ri] = mf;
      td.addEventListener('mousedown', e => { if (e.target === td) { e.preventDefault(); mf.focus(); } });
    });
    tbl.appendChild(tr);
  }
  updateRow(r);
}
function focusCell(r, ci, ri, end) {
  if (ci < 0 || ci >= r.cols.length) return;
  const nr = tableDims(r);
  if (ri >= nr) { focusSibling(r, 1); return; }
  const mf = r.cmf[ci] && r.cmf[ci][ri]; if (mf) { mf.focus(); if (end) mf.moveToRightEnd(); }
}
function bindGutter(r, el, isTable) {
  const gut = el.querySelector('.gut'), ico = el.querySelector('.ico');
  if (ico && !isTable) {
    ico.addEventListener('click', e => { e.stopPropagation(); if (ico.dataset.long) { delete ico.dataset.long; return; } const res = results.get(r.id); if (!res || !res.graph) return; r.hidden = !r.hidden; updateRow(r); requestDraw(); commit(); });
    bindStyleOpen(ico, () => ({ row: r }));
  }
  // drag to reorder
  gut.addEventListener('pointerdown', e => {
    if (e.target.closest('.ico,.play')) return;
    const y0 = e.clientY; let started = false, marker = null;
    const move = ev => {
      if (!started && Math.abs(ev.clientY - y0) > 5) { started = true; el.classList.add('dragging'); marker = document.createElement('div'); marker.className = 'dropline'; }
      if (!started) return;
      const rowsEls = [...listEl.querySelectorAll('.row')].filter(x => x !== el);
      let before = null; for (const x of rowsEls) { const b = x.getBoundingClientRect(); if (ev.clientY < b.top + b.height / 2) { before = x; break; } }
      if (before) listEl.insertBefore(marker, before); else listEl.appendChild(marker);
    };
    const up = () => {
      window.removeEventListener('pointermove', move); window.removeEventListener('pointerup', up);
      if (!started) { if (r.type === 'expr') { r.mf.focus(); } return; }
      el.classList.remove('dragging');
      const nextEl = marker.nextElementSibling; marker.remove();
      const i = state.rows.indexOf(r); state.rows.splice(i, 1);
      const j = nextEl ? state.rows.findIndex(x => x.el === nextEl) : state.rows.length;
      state.rows.splice(j < 0 ? state.rows.length : j, 0, r);
      if (nextEl) listEl.insertBefore(el, nextEl); else listEl.appendChild(el);
      const ghost = state.rows.filter(x => x.type === 'expr' && !x.latex);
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
function setMF(r) { if (r.mf && r.mf.latex() !== r.latex) { silent = true; r.mf.latex(r.latex); silent = false; } }
function focusRow(r) { if (r.type === 'expr') { r.mf.focus(); r.mf.moveToRightEnd(); } else if (r.type === 'note') r.el.querySelector('textarea').focus(); else if (r.type === 'table') r.hmf[0].focus(); }
function focusSibling(r, d) { const i = state.rows.indexOf(r) + d; if (i >= 0 && i < state.rows.length) focusRow(state.rows[i]); }
function insertAfter(r, nr) {
  const i = state.rows.indexOf(r);
  state.rows.splice(i + 1, 0, nr); nr.el = makeRow(nr); r.el.after(nr.el);
  updateList(); focusRow(nr); commit();
}
function deleteRow(r, focusPrev) {
  const i = state.rows.indexOf(r); if (i < 0) return;
  r.playing = false; state.rows.splice(i, 1); r.el.remove();
  if (selectedId === r.id) selectedId = null; if (trace && trace.item.row === r) trace = null;
  ensureGhost(true); refresh(); commit();
  if (focusPrev && i > 0) focusRow(state.rows[i - 1]);
}
function convertToNote(r) { const i = state.rows.indexOf(r); const n = newNote(''); state.rows.splice(i, 1, n); n.el = makeRow(n); r.el.replaceWith(n.el); ensureGhost(true); refresh(); commit(); focusRow(n); }
function ensureGhost(append) {
  const last = state.rows[state.rows.length - 1];
  if (!last || last.type !== 'expr' || last.latex.trim() !== '') { const nr = newExpr(); colorIdx--; nr.color = COLORS[colorIdx % COLORS.length]; state.rows.push(nr); if (append) { nr.el = makeRow(nr); listEl.appendChild(nr.el); } }
}
function select(id) {
  if (selectedId === id) return;
  selectedId = id;
  for (const r of state.rows) r.el && r.el.classList.toggle('sel', r.id === id);
  const r = state.rows.find(r => r.id === id);
  if (r && r.el && !r.el.contains(document.activeElement)) r.el.scrollIntoView({ block: 'nearest' });
  pinnedPoi = null; requestDraw();
}
function blurAll() { const a = document.activeElement; if (a && a !== document.body && listEl.contains(a)) a.blur(); }
function updateList() {
  state.rows.forEach((r, i) => { if (!r.el) { r.el = makeRow(r); listEl.appendChild(r.el); } r.el.querySelector('.idx').textContent = i + 1; updateRow(r); });
  $('#undoBtn').disabled = hIdx <= 0; $('#redoBtn').disabled = hIdx >= hist.length - 1;
}
function updateRow(r) {
  const el = r.el; if (!el) return;
  const res = results.get(r.id) || {};
  el.classList.toggle('sel', r.id === selectedId);
  if (r.type === 'note') return;
  if (r.type === 'table') return updateTable(r, res);
  const last = r === state.rows[state.rows.length - 1];
  el.classList.toggle('ghost', last && !r.latex.trim());
  el.style.setProperty('--c', r.color);
  const ico = el.querySelector('.ico'), gx = el.querySelector('.gx'), ex = el.querySelector('.ex');
  ico.className = 'ico'; ico.title = '';
  if (res.error) { ico.classList.add('err'); if (!ico.querySelector('svg')) ico.insertAdjacentHTML('beforeend', ERR_ICON); ico.title = res.error; }
  else { const s = ico.querySelector('svg'); if (s) s.remove(); if (res.graph) { if (!r.hidden) ico.classList.add('on'); if (res.point) ico.classList.add('pt'); ico.title = (r.hidden ? 'Show' : 'Hide') + ' · right-click or hold for style'; } else ico.classList.add('none'); }
  if (res.slider) {
    if (!gx.firstChild) { gx.innerHTML = `<button class="play" aria-label="Play"></button>`; gx.firstChild.onclick = () => { r.playing = !r.playing; r.dir = r.dir || 1; updateRow(r); if (r.playing) startAnim(); }; }
    gx.firstChild.innerHTML = r.playing ? PAUSE : PLAY;
  } else { gx.innerHTML = ''; r.playing = false; }
  const kind = res.error ? (res.missing && res.missing.length ? 'miss' : 'err') : res.slider ? 'slider' : res.reg ? 'reg' : (res.value !== undefined) ? 'val' : res.domain ? 'dom' : '';
  if (ex.dataset.kind !== kind) { ex.dataset.kind = kind; ex.innerHTML = ''; delete ex.dataset.sig; }
  if (kind === 'err') { ex.innerHTML = `<div class="errmsg"></div>`; ex.firstChild.textContent = res.error; }
  else if (kind === 'miss') {
    const sig = res.missing.join(',');
    if (ex.dataset.sig !== sig) {
      ex.dataset.sig = sig;
      ex.innerHTML = `<div class="sugg">add slider: ${res.missing.map(v => `<button data-v="${esc(v)}"></button>`).join('')}${res.missing.length > 1 ? '<button data-all="1" style="font:13px var(--ui)">all</button>' : ''}</div>`;
      ex.querySelectorAll('button[data-v]').forEach(b => MQ.StaticMath(b).latex(nameToLatex(b.dataset.v)));
      ex.querySelectorAll('button').forEach(b => b.onclick = () => addSliders(r, b.dataset.all ? res.missing : [b.dataset.v]));
    }
  }
  else if (kind === 'val') { if (!ex.firstChild) ex.innerHTML = `<div class="val"></div>`; ex.firstChild.innerHTML = '= ' + E.fmt(res.value); }
  else if (kind === 'reg') {
    const ps = res.reg.params.map(([p, v]) => `<span>${esc(E.dispName(p))} = ${E.fmt(v)}</span>`).join('');
    ex.innerHTML = `<div class="reg"><h5>PARAMETERS</h5><div class="ps">${ps}</div><h5>STATISTICS</h5><div class="ps"><span>R² = ${E.fmt(res.reg.r2)}</span>${res.reg.r !== undefined && /^\s*[a-zA-Z]\s*[a-zA-Z](_\{?\w+\}?)?\s*\+\s*[a-zA-Z]\s*$/.test(r.latex.split('\\sim')[1] || '') ? `<span>r = ${E.fmt(res.reg.r)}</span>` : ''}</div></div>`;
  }
  else if (kind === 'slider') sliderUI(r, res, ex);
  else if (kind === 'dom') {
    const v = res.domain, isP = v === 'θ';
    if (!ex.firstChild) {
      ex.innerHTML = `<div class="dom"><input data-k="tmin" aria-label="Domain start"> ≤ <i>${v}</i> ≤ <input data-k="tmax" aria-label="Domain end"></div>`;
      ex.querySelectorAll('input').forEach(l => { l.addEventListener('change', () => { const val = evalConst(l.value); r[l.dataset.k] = isFinite(val) ? val : null; updateRow(r); requestDraw(); commit(); }); l.addEventListener('keydown', e => { if (e.key === 'Enter') l.blur(); }); });
    }
    const [a, b] = ex.querySelectorAll('input');
    if (document.activeElement !== a) a.value = r.tmin != null ? fmtNum(r.tmin, 4) : '0';
    if (document.activeElement !== b) b.value = r.tmax != null ? fmtNum(r.tmax, 4) : (isP ? '12π' : '1');
  }
}
function sliderUI(r, res, ex) {
  const cur = res.slider.value;
  if (cur < r.smin) r.smin = Math.floor(cur); if (cur > r.smax) r.smax = Math.ceil(cur);
  if (!ex.querySelector('.sl')) {
    ex.innerHTML = `<div class="sl"><button class="lim" data-k="smin"></button><input type="range" aria-label="Slider"><button class="lim" data-k="smax"></button></div><div class="slx" hidden><input data-k="smin" aria-label="Minimum"> ≤ <span class="nm"></span> ≤ <input data-k="smax" aria-label="Maximum"><label>Step <input data-k="sstep" aria-label="Step" placeholder="auto"></label></div>`;
    const rng = ex.querySelector('[type=range]'), slx = ex.querySelector('.slx');
    rng.addEventListener('input', () => { setVar(res.slider.name, +rng.value); refresh(); });
    rng.addEventListener('change', commit);
    ex.querySelectorAll('.lim').forEach(b => b.onclick = () => { slx.hidden = !slx.hidden; if (!slx.hidden) slx.querySelector(`[data-k=${b.dataset.k}]`).focus(); });
    slx.querySelectorAll('input').forEach(l => {
      l.addEventListener('change', () => { const k = l.dataset.k; if (k === 'sstep') { r.sstep = l.value.trim(); } else { const v = evalConst(l.value); if (isFinite(v)) r[k] = v; } if (r.smin >= r.smax) r.smax = r.smin + 1; refresh(); commit(); });
      l.addEventListener('keydown', e => { if (e.key === 'Enter') { l.blur(); slx.hidden = true; } });
    });
  }
  const rng = ex.querySelector('[type=range]'), [bmin, bmax] = ex.querySelectorAll('.lim'), slx = ex.querySelector('.slx');
  rng.min = r.smin; rng.max = r.smax; rng.step = sliderStep(r);
  if (document.activeElement !== rng) rng.value = cur;
  bmin.textContent = fmtNum(r.smin, 6).replace('-', '−'); bmax.textContent = fmtNum(r.smax, 6).replace('-', '−');
  const [i1, i2, i3] = slx.querySelectorAll('input');
  if (document.activeElement !== i1) i1.value = fmtNum(r.smin, 6); if (document.activeElement !== i2) i2.value = fmtNum(r.smax, 6); if (document.activeElement !== i3) i3.value = r.sstep || '';
  slx.querySelector('.nm').textContent = E.dispName(res.slider.name);
}
function updateTable(r, res) {
  const ths = r.el.querySelectorAll('th');
  r.cols.forEach((c, ci) => {
    const info = res.cols && res.cols[ci] || {};
    const th = ths[ci]; if (!th) return;
    const ico = th.querySelector('.ico'); if (ico) { ico.style.setProperty('--c', c.color); ico.classList.toggle('on', !c.hidden); }
    const w = th.querySelector('.w'); w.hidden = !info.error; w.title = info.error || '';
    // computed column values
    const rowsEls = r.el.querySelectorAll('tr');
    if (info.computed && info.values) {
      for (let ri = 1; ri < rowsEls.length; ri++) {
        const td = rowsEls[ri].children[ci]; if (!td) continue; td.classList.add('comp');
        const mf = r.cmf[ci] && r.cmf[ci][ri - 1];
        if (mf && !c.cells[ri - 1]) { const v = info.values[ri - 1]; const t = v === undefined ? '' : E.fmt(v, false).replace('−', '-'); if (mf.latex() !== t) { silent = true; mf.latex(t); silent = false; } }
      }
    }
  });
  const ex = r.el.querySelector('.ex');
  const err = res.cols && res.cols.find(c => c.error);
  ex.innerHTML = err ? `<div class="errmsg"></div>` : ''; if (err) ex.firstChild.textContent = err.error;
}
function addSliders(r, names) {
  const i = state.rows.indexOf(r);
  const add = names.map(n => newExpr(`${nameToLatex(n)}=1`));
  state.rows.splice(i, 0, ...add);
  add.forEach(nr => { nr.el = makeRow(nr); r.el.before(nr.el); });
  refresh(); commit();
}
function evalConst(s) {
  try { const a = E.parse(String(s).replace(/π/g, '\\pi ').replace(/τ/g, '\\tau ')); if (!a) return NaN; const v = E.compile(a)(E.S, []); return typeof v === 'number' ? v : NaN; } catch (e) { return NaN; }
}

/* ---------- style popover ---------- */
const stylem = $('#stylem');
function openStyle(anchor, tgt) {
  const { row, col } = tgt; const o = col != null ? row.cols[col] : row;
  const res = results.get(row.id) || {};
  const isPt = col != null || res.point || items.some(i => i.id === row.id && i.type === 'points');
  const isFill = items.some(i => i.id === row.id && (i.type === 'ineq' || i.type === 'poly' || ((i.type === 'fx' || i.type === 'fy') && i.op !== '=')));
  const ico = (svg, k, v, on) => `<button data-k="${k}" data-v="${v}" class="${on ? 'on' : ''}" title="${v}">${svg}</button>`;
  const L = (d) => `<svg width="40" height="12"><path d="M3 6h34" stroke="#333" stroke-width="2.5" stroke-linecap="round" ${d}/></svg>`;
  let html = `<div class="sw">${[...COLORS, ...MORE_COLORS].map(c => `<button data-c="${c}" class="${c === o.color ? 'on' : ''}" style="background:${c}" aria-label="Colour ${c}"></button>`).join('')}</div>`;
  if (isPt) {
    html += `<div>Point style</div><div class="opts">${ico('<svg width="16" height="16"><circle cx="8" cy="8" r="5" fill="#333"/></svg>', 'ps', 'point', o.ps === 'point')}${ico('<svg width="16" height="16"><circle cx="8" cy="8" r="5" fill="#fff" stroke="#333" stroke-width="2"/></svg>', 'ps', 'open', o.ps === 'open')}${ico('<svg width="16" height="16"><path d="M3 3l10 10M13 3L3 13" stroke="#333" stroke-width="2.2" stroke-linecap="round"/></svg>', 'ps', 'cross', o.ps === 'cross')}${col != null ? ico('<span style="font-size:11px">none</span>', 'ps', 'none', o.ps === 'none') : ''}</div>`;
    html += `<label>Size <input type="range" data-r="psz" min="4" max="24" step="1" value="${o.psz}"></label>`;
  }
  if (!isPt || col != null) {
    if (col != null) html += `<label><span>Connect points with lines</span><input type="checkbox" data-b="lines" ${o.lines ? 'checked' : ''}></label>`;
    html += `<div>Line style</div><div class="opts">${ico(L(''), 'ls', 'solid', o.ls === 'solid')}${ico(L('stroke-dasharray="8 6"'), 'ls', 'dashed', o.ls === 'dashed')}${ico(L('stroke-dasharray="0.1 6"'), 'ls', 'dotted', o.ls === 'dotted')}</div>`;
    html += `<label>Thickness <input type="range" data-r="lw" min="1" max="10" step="0.5" value="${o.lw}"></label>`;
  }
  if (isFill) html += `<label>Fill opacity <input type="range" data-r="op" min="0" max="1" step="0.05" value="${o.op}"></label>`;
  if (isPt && col == null) html += `<label><span>Label</span><input type="checkbox" data-b="label" ${o.label ? 'checked' : ''}></label><label ${o.label ? '' : 'hidden'} class="lt"><input type="text" data-t="ltext" placeholder="(x, y) by default" value="${esc(o.ltext || '')}"></label>`;
  if (col == null) html += `<div class="acts"><button data-a="dup">Duplicate</button>${items.some(i => i.id === row.id && i.type === 'fx') && res.kind !== 'reg' ? '<button data-a="table">Convert to table</button>' : ''}<button data-a="del">Delete</button></div>`;
  stylem.innerHTML = html;
  const b = anchor.getBoundingClientRect();
  stylem.hidden = false;
  const h = stylem.offsetHeight;
  stylem.style.left = Math.min(window.innerWidth - 262, b.right + 8) + 'px';
  stylem.style.top = Math.max(6, Math.min(window.innerHeight - h - 6, b.top - 10)) + 'px';
  const upd = () => { requestDraw(); updateRow(row); saveSoon(); commitSoon(); };
  stylem.querySelectorAll('[data-c]').forEach(x => x.onclick = () => { o.color = x.dataset.c; stylem.querySelectorAll('[data-c]').forEach(y => y.classList.toggle('on', y === x)); upd(); });
  stylem.querySelectorAll('[data-k]').forEach(x => x.onclick = () => { o[x.dataset.k] = x.dataset.v; stylem.querySelectorAll(`[data-k=${x.dataset.k}]`).forEach(y => y.classList.toggle('on', y === x)); upd(); });
  stylem.querySelectorAll('[data-r]').forEach(x => x.oninput = () => { o[x.dataset.r] = +x.value; upd(); });
  stylem.querySelectorAll('[data-b]').forEach(x => x.onchange = () => { o[x.dataset.b] = x.checked; const lt = stylem.querySelector('.lt'); if (lt) lt.hidden = !o.label; upd(); });
  stylem.querySelectorAll('[data-t]').forEach(x => x.oninput = () => { o[x.dataset.t] = x.value; upd(); });
  stylem.querySelectorAll('[data-a]').forEach(x => x.onclick = () => {
    stylem.hidden = true;
    if (x.dataset.a === 'del') deleteRow(row, false);
    else if (x.dataset.a === 'dup') { const c = JSON.parse(JSON.stringify(strip(row))); insertAfter(row, { ...newExpr(), ...c, id: uid++, color: nextColor() }); refresh(); }
    else if (x.dataset.a === 'table') convertToTable(row);
  });
}
function convertToTable(row) {
  const res = results.get(row.id);
  let rhs = row.latex;
  const m = /^\s*(?:y|[a-zA-Z](?:_\{?\w+\}?)?\\left\(x\\right\))\s*=(.*)$/.exec(row.latex);
  if (m) rhs = m[1];
  if (res && res.kind === 'fndef') rhs = row.latex.slice(0, row.latex.indexOf('=')).replace(/\\left\(x\\right\)/, '\\left(x_1\\right)');
  else rhs = rhs.replace(/(\\operatorname\{[^}]*\}|\\[a-zA-Z]+)|x(?!_)/g, (s, cmd) => cmd ? cmd : 'x_1');
  const t = newTable([{ latex: 'x_1', cells: ['-2', '-1', '0', '1', '2'] }, { latex: rhs, cells: [] }].map(c => ({ ...c, color: row.color, hidden: false, ps: 'point', psz: 9, lines: false, ls: 'solid', lw: 2.5 })));
  insertAfter(row, t); refresh();
}
const strip = r => { const o = {}; for (const k in r) if (!['el', 'mf', 'hmf', 'cmf', 'playing', 'dir'].includes(k)) o[k] = r[k]; return o; };

/* ---------- keypad ---------- */
const keypad = $('#keypad');
let kTab = 'main';
const K = (label, act, cls = '') => ({ label, act, cls });
const MAIN_L = [[K('<i>x</i>', 'x'), K('<i>y</i>', 'y'), K('a<sup>2</sup>', '^2'), K('a<sup>b</sup>', '^')], [K('(', '('), K(')', ')'), K('&lt;', '<'), K('&gt;', '>')],
  [K('|a|', '|'), K(',', ','), K('≤', 'cmd:\\le'), K('≥', 'cmd:\\ge')], [K('<i>θ</i>', 'cmd:\\theta'), K('√', 'cmd:\\sqrt'), K('π', 'cmd:\\pi'), K('<i>a</i><sub>b</sub>', '_')]];
const MAIN_N = [[K('7', '7'), K('8', '8'), K('9', '9'), K('÷', '/', 'd')], [K('4', '4'), K('5', '5'), K('6', '6'), K('×', '*', 'd')], [K('1', '1'), K('2', '2'), K('3', '3'), K('−', '-', 'd')], [K('0', '0'), K('.', '.'), K('=', '='), K('+', '+', 'd')]];
const MAIN_R = [[K('functions', 'tab:fn', 'u d'), K('ABC', 'tab:abc', 'u d')], [K('←', 'key:Left', 'd'), K('→', 'key:Right', 'd')], [K('⌫', 'key:Backspace', 'd'), K('↵', 'enter', 'b')], [K('d/dx', 'ddx', 'u'), K('∫', 'cmd:\\int', '')]];
const FUNCS = {
  'Trig': ['sin', 'cos', 'tan', 'csc', 'sec', 'cot'], 'Inverse trig': ['arcsin', 'arccos', 'arctan', 'arccsc', 'arcsec', 'arccot'], 'Hyperbolic': ['sinh', 'cosh', 'tanh', 'csch', 'sech', 'coth'],
  'Calculus': ['d/dx', "f'", '∫', 'Σ', 'Π', 'exp', 'ln', 'log', 'logₐ'], 'Statistics': ['total', 'min', 'max', 'length', 'mean', 'median', 'quartile', 'quantile', 'stdev', 'stdevp', 'var', 'mad', 'cov', 'corr', 'spearman'],
  'List operations': ['[1...n]', 'sort', 'shuffle', 'unique', 'join', 'random'], 'Distributions': ['normaldist', 'tdist', 'binomialdist', 'poissondist', 'uniformdist', 'pdf', 'cdf'],
  'Number theory': ['lcm', 'gcd', 'mod', 'floor', 'ceil', 'round', 'abs', 'sign', 'ⁿ√', 'n!', 'nCr', 'nPr'], 'Geometry': ['polygon', 'distance', 'midpoint'], 'Regression': ['~'],
};
function renderKeypad() {
  const grid = (rows, cols) => `<div class="kg" style="grid-template-columns:repeat(${cols},auto)">${rows.flat().map(k => `<button class="k ${k.cls}" data-a="${esc(k.act)}">${k.label}</button>`).join('')}</div>`;
  let html = `<button class="x" id="kclose" aria-label="Hide keypad">×</button>`;
  if (kTab === 'main') html += grid(MAIN_L, 4) + grid(MAIN_N, 4) + grid(MAIN_R, 2);
  else if (kTab === 'abc') {
    const L = 'qwertyuiop asdfghjkl zxcvbnm'.split(' ');
    html += `<div class="kg" style="gap:6px">${L.map(r => `<div style="display:flex;gap:6px;justify-content:center">${[...r].map(c => `<button class="k" data-a="${c}"><i>${c}</i></button>`).join('')}</div>`).join('')}</div>` + grid([[K('123', 'tab:main', 'u d')], [K('⌫', 'key:Backspace', 'd')], [K('↵', 'enter', 'b')]], 1);
  } else {
    html += `<div class="fpanel">${Object.entries(FUNCS).map(([h, fs]) => `<h5>${h}</h5>` + fs.map(f => `<button class="k u" data-a="fn:${esc(f)}">${esc(f)}</button>`).join('')).join('')}</div>` + grid([[K('123', 'tab:main', 'u d')], [K('ABC', 'tab:abc', 'u d')], [K('⌫', 'key:Backspace', 'd')]], 1);
  }
  keypad.innerHTML = html;
  keypad.querySelector('#kclose').onclick = () => { keypad.hidden = true; $('#kbtn').hidden = false; };
  keypad.querySelectorAll('[data-a]').forEach(b => { b.addEventListener('mousedown', e => e.preventDefault()); b.onclick = () => keyAct(b.dataset.a); });
}
function targetMF() {
  if (lastMF && document.contains(lastMF.el())) return lastMF;
  const r = state.rows.find(r => r.type === 'expr' && !r.latex) || state.rows[state.rows.length - 1]; return r && r.mf;
}
function keyAct(a) {
  if (a.startsWith('tab:')) { kTab = a.slice(4); renderKeypad(); return; }
  const mf = targetMF(); if (!mf) return;
  mf.focus();
  if (a.startsWith('cmd:')) mf.cmd(a.slice(4));
  else if (a.startsWith('key:')) mf.keystroke(a.slice(4));
  else if (a === 'enter') { const r = state.rows.find(r => r.mf === mf); if (r) insertAfter(r, newExpr()); else mf.keystroke('Enter'); }
  else if (a === 'ddx') mf.write('\\frac{d}{dx}');
  else if (a.startsWith('fn:')) {
    const f = a.slice(3);
    const map = { 'd/dx': () => mf.write('\\frac{d}{dx}'), "f'": () => mf.typedText("f'("), '∫': () => mf.cmd('\\int'), 'Σ': () => mf.cmd('\\sum'), 'Π': () => mf.cmd('\\prod'), 'logₐ': () => { mf.write('\\log_{ }'); mf.keystroke('Left'); }, '[1...n]': () => { mf.typedText('['); mf.typedText('1...'); }, 'ⁿ√': () => mf.cmd('\\nthroot'), 'n!': () => mf.typedText('!'), '~': () => mf.cmd('\\sim'), 'pdf': () => mf.typedText('.pdf('), 'cdf': () => mf.typedText('.cdf(') };
    if (map[f]) map[f](); else { mf.typedText(f); mf.typedText('('); }
  }
  else if (a === '^2') { mf.typedText('^2'); mf.keystroke('Right'); }
  else if (a === '|') mf.typedText('|');
  else mf.typedText(a);
}
$('#kbtn').onclick = () => { keypad.hidden = false; $('#kbtn').hidden = true; kTab = 'main'; renderKeypad(); };

/* ---------- slider animation ---------- */
let animOn = false, animT = 0;
function startAnim() { if (animOn) return; animOn = true; animT = performance.now(); requestAnimationFrame(animStep); }
function animStep(now) {
  const dt = Math.min(0.1, (now - animT) / 1000); animT = now;
  const playing = state.rows.filter(r => r.playing && results.get(r.id)?.slider);
  if (!playing.length) { animOn = false; return; }
  for (const r of playing) {
    const sl = results.get(r.id).slider, range = r.smax - r.smin; let v = sl.value + r.dir * range * dt / 4;
    if (v > r.smax) { v = r.smax; r.dir = -1; } if (v < r.smin) { v = r.smin; r.dir = 1; }
    sl.value = v; setVar(sl.name, v);
  }
  refresh(); requestAnimationFrame(animStep);
}

/* ======================= refresh / history / storage ======================= */
let histTimer = null;
function refresh(typing) {
  analyze();
  updateList();
  if (trace && !items.includes(trace.item)) {
    const ni = items.find(p => p.id === trace.item.id && p.sub === trace.item.sub && p.col === trace.item.col);
    if (ni) { const pt = trace.pt; trace.item = ni; if (ni.type === 'fx') { const y = ni.f(trace.x); if (isFinite(y)) trace.y = y; } else if (pt && ni.pts) { trace.pt = ni.pts[0]; trace.x = ni.pts[0].x; trace.y = ni.pts[0].y; } }
    else trace = null;
  }
  requestDraw();
  if (typing) commitSoon();
  saveSoon();
}
const hist = []; let hIdx = -1;
const snap = () => JSON.stringify({ rows: state.rows.map(strip) });
function commitSoon() { clearTimeout(histTimer); histTimer = setTimeout(commit, 600); }
function commit() {
  clearTimeout(histTimer); histTimer = null;
  const s = snap(); if (hist[hIdx] === s) return;
  hist.splice(hIdx + 1); hist.push(s); if (hist.length > 300) hist.shift(); hIdx = hist.length - 1;
  $('#undoBtn').disabled = hIdx <= 0; $('#redoBtn').disabled = true;
}
function restore(s) {
  const d = JSON.parse(s);
  state.rows.forEach(r => r.playing = false);
  state.rows = d.rows.map(x => ({ ...x, id: x.id }));
  uid = Math.max(uid, ...state.rows.map(r => r.id + 1));
  while (state.rows.length > 1 && state.rows[state.rows.length - 1].type === 'expr' && !state.rows[state.rows.length - 1].latex && state.rows[state.rows.length - 2].type === 'expr' && !state.rows[state.rows.length - 2].latex) state.rows.pop();
  selectedId = null; trace = null;
  analyze(); buildList(); requestDraw(); saveSoon();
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
const KEY = 'graphcalc-v2'; let saveT = null;
const serial = () => ({ v: 2, rows: state.rows.map(strip), view: { ...V }, title: state.title, set: state.set });
function saveSoon() { clearTimeout(saveT); saveT = setTimeout(() => { try { localStorage.setItem(KEY, JSON.stringify(serial())); } catch (e) { } }, 300); }
function loadData(d) {
  state.rows.forEach(r => r.playing = false);
  state.rows = (d.rows || []).map(r => ({ ...r }));
  uid = Math.max(1, ...state.rows.map(r => r.id + 1)); colorIdx = state.rows.length;
  if (d.view && d.view.kx) Object.assign(V, d.view); else { V.cx = V.cy = 0; V.kx = V.ky = defaultK(); }
  state.title = d.title || 'Untitled Graph'; Object.assign(state.set, d.set || {});
}
function load() { try { const d = JSON.parse(localStorage.getItem(KEY) || 'null'); if (!d) return false; loadData(d); return true; } catch (e) { return false; } }
function saveFile() {
  try {
    const blob = new Blob([JSON.stringify(serial(), null, 1)], { type: 'application/json' });
    const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = (state.title || 'graph').replace(/[^\w\- ]+/g, '') + '.json';
    document.body.appendChild(a); a.click(); setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 500);
  } catch (e) { }
}
$('#fileIn').onchange = async e => {
  const f = e.target.files[0]; if (!f) return;
  try { const d = JSON.parse(await f.text()); loadData(d); titleEl.value = state.title; applySettings(); analyze(); buildList(); requestDraw(); commit(); saveSoon(); } catch (err) { }
  e.target.value = '';
};

/* ======================= menus & settings ======================= */
function closePopups() { stylem.hidden = true; $('#menu').hidden = true; $('#help').hidden = true; $('#settings').hidden = true; $('#addMenu').hidden = true; }
document.addEventListener('pointerdown', e => {
  if (!e.target.closest('#stylem') && !e.target.closest('.ico')) stylem.hidden = true;
  if (!e.target.closest('#menu') && !e.target.closest('#menuBtn')) $('#menu').hidden = true;
  if (!e.target.closest('#help') && !e.target.closest('#helpBtn')) $('#help').hidden = true;
  if (!e.target.closest('#settings') && !e.target.closest('#wrench')) $('#settings').hidden = true;
  if (!e.target.closest('#addMenu') && !e.target.closest('#addBtn')) $('#addMenu').hidden = true;
});
const addMenu = $('#addMenu');
addMenu.innerHTML = `<button data-t="expr"><b style="font:italic 16px 'Times New Roman';width:20px">x</b>expression</button><button data-t="note"><b style="width:20px;font-size:16px">"</b>note</button><button data-t="table"><svg width="20" height="18" viewBox="0 0 22 20"><rect x="1" y="1" width="20" height="18" rx="1.5" fill="none" stroke="#555" stroke-width="1.5"/><path d="M1 7h20M11 1v18" stroke="#555" stroke-width="1.5"/></svg>table</button>`;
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
$('#clearBtn').onclick = () => { state.rows.forEach(r => r.playing = false); colorIdx = 0; state.rows = [newExpr()]; selectedId = null; trace = null; analyze(); buildList(); requestDraw(); commit(); saveSoon(); };
$('#collapseBtn').onclick = () => { $('#panel').classList.add('collapsed'); $('#expand').hidden = false; };
$('#expand').onclick = () => { $('#panel').classList.remove('collapsed'); $('#expand').hidden = true; };
$('#wrench').onclick = () => { const s = $('#settings'); s.hidden = !s.hidden; if (!s.hidden) buildSettings(); };
const titleEl = $('#title');
titleEl.oninput = () => { state.title = titleEl.value; document.title = (titleEl.value || 'Untitled Graph') + ' | Graphing Calculator'; saveSoon(); };
titleEl.onkeydown = e => { if (e.key === 'Enter') titleEl.blur(); };
// panel resizer
$('#resizer').addEventListener('pointerdown', e => {
  e.preventDefault(); const x0 = e.clientX, w0 = $('#panel').offsetWidth;
  const mv = ev => { const w = Math.max(260, Math.min(window.innerWidth - 200, w0 + ev.clientX - x0)); document.documentElement.style.setProperty('--pw', w + 'px'); };
  const up = () => { window.removeEventListener('pointermove', mv); window.removeEventListener('pointerup', up); };
  window.addEventListener('pointermove', mv); window.addEventListener('pointerup', up);
});
function buildSettings() {
  const s = state.set, el = $('#settings');
  el.innerHTML = `<label><input type="checkbox" data-s="grid" ${s.grid ? 'checked' : ''}> Grid</label>
  <label><input type="checkbox" data-s="minor" ${s.minor ? 'checked' : ''}> Minor gridlines</label>
  <label><input type="checkbox" data-s="nums" ${s.nums ? 'checked' : ''}> Axis numbers</label>
  <div class="ax"><label><input type="checkbox" data-s="xaxis" ${s.xaxis ? 'checked' : ''}> X-axis</label><input type="text" data-l="xlabel" placeholder="label" value="${esc(s.xlabel)}"></div>
  <div class="ax"><label><input type="checkbox" data-s="yaxis" ${s.yaxis ? 'checked' : ''}> Y-axis</label><input type="text" data-l="ylabel" placeholder="label" value="${esc(s.ylabel)}"></div>
  <h4>WINDOW</h4>
  <div class="win"><input data-w="xmin"><span>≤</span><i>x</i><span>≤</span><input data-w="xmax"></div>
  <div class="win"><input data-w="ymin"><span>≤</span><i>y</i><span>≤</span><input data-w="ymax"></div>
  <div class="seg"><button data-a="rad" class="${s.deg ? '' : 'on'}">Radians</button><button data-a="deg" class="${s.deg ? 'on' : ''}">Degrees</button></div>
  <label style="margin-top:8px"><input type="checkbox" data-s="projector" ${s.projector ? 'checked' : ''}> Projector mode</label>`;
  el.querySelectorAll('[data-s]').forEach(c => c.onchange = () => { s[c.dataset.s] = c.checked; requestDraw(); saveSoon(); });
  el.querySelectorAll('[data-l]').forEach(c => c.oninput = () => { s[c.dataset.l] = c.value; requestDraw(); saveSoon(); });
  el.querySelectorAll('[data-a]').forEach(b => b.onclick = () => { s.deg = b.dataset.a === 'deg'; buildSettings(); refresh(); });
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
  syncWindowInputs(true);
}
function syncWindowInputs(force) {
  const el = $('#settings'); if (el.hidden) return;
  const vals = { xmin: mx(0), xmax: mx(W), ymin: my(H), ymax: my(0) };
  el.querySelectorAll('[data-w]').forEach(i => { if (force || document.activeElement !== i) i.value = fmtC(vals[i.dataset.w]).replace('−', '-'); });
}
function applySettings() { E.ANG = state.set.deg ? Math.PI / 180 : 1; }

const EXAMPLES = [
  { name: 'Blank graph', rows: [] },
  { name: 'Parabola with sliders', rows: ['y=a\\left(x-h\\right)^2+k', 'a=1', 'h=2', 'k=-3'] },
  { name: 'Derivatives & integrals', rows: ['f\\left(x\\right)=\\sin\\left(x\\right)+\\frac{x}{3}', "y=f'\\left(x\\right)", 'y=\\int_{0}^{x}f\\left(t\\right)dt', '\\frac{d}{dx}\\left(x^3\\right)'] },
  { name: 'Table + regression', table: true },
  { name: 'Lists & statistics', rows: ['L=\\left[1,4,2,8,5,7\\right]', '\\operatorname{mean}\\left(L\\right)', '\\operatorname{stdev}\\left(L\\right)', 'y=\\left[1,2,3\\right]\\sin\\left(x\\right)', '\\left(\\left[1...6\\right],L\\right)'] },
  { name: 'Circle & inequalities', rows: ['x^2+y^2=16', 'y<\\sin\\left(x\\right)+1', '\\left|x\\right|+\\left|y\\right|\\le2'] },
  { name: 'Polar rose', rows: ['r=4\\cos\\left(n\\theta\\right)', 'n=3'] },
  { name: 'Parametric', rows: ['\\left(4\\sin\\left(6\\pi t+d\\right),4\\sin\\left(4\\pi t\\right)\\right)', 'd=0'] },
  { name: 'Tangent line & draggable point', rows: ['f\\left(x\\right)=\\frac{x^3}{4}-2x', '\\left(p,f\\left(p\\right)\\right)', 'p=1.5', "y=f'\\left(p\\right)\\left(x-p\\right)+f\\left(p\\right)"] },
  { name: 'Piecewise, sums & polygons', rows: ['y=\\left\\{x<0:-x,x<2:x^2,4\\right\\}', 'y=\\sum_{n=1}^{5}\\frac{\\sin\\left(\\left(2n-1\\right)x\\right)}{2n-1}', '\\operatorname{polygon}\\left(\\left(-6,-2\\right),\\left(-3,-2\\right),\\left(-4.5,-5\\right)\\right)'] },
  { name: 'Normal distribution', rows: ['y=\\operatorname{normaldist}\\left(0,1\\right).\\operatorname{pdf}\\left(x\\right)', '\\operatorname{normaldist}\\left(0,1\\right).\\operatorname{cdf}\\left(-1,1\\right)'] },
];
function loadExample(ex) {
  state.rows.forEach(r => r.playing = false); colorIdx = 0;
  state.rows = (ex.rows || []).map(t => newExpr(t));
  if (ex.table) {
    const t = newTable([{ latex: 'x_1', cells: ['1', '2', '3', '4', '5', '6'] }, { latex: 'y_1', cells: ['2.3', '4.1', '5.8', '8.4', '9.7', '12.2'] }].map(c => ({ ...c, color: nextColor(), hidden: false, ps: 'point', psz: 9, lines: false, ls: 'solid', lw: 2.5 })));
    state.rows = [t, newExpr('y_1\\sim mx_1+b'), newExpr('y_1\\sim ae^{kx_1}')];
  }
  const k = defaultK(); V.cx = 0; V.cy = 0; V.kx = V.ky = k;
  if (ex.table) { V.cx = 4; V.cy = 6; }
  selectedId = null; trace = null;
  titleEl.value = state.title = ex.rows && !ex.rows.length ? 'Untitled Graph' : ex.name;
  analyze(); buildList(); requestDraw(); commit(); saveSoon();
}
const menu = $('#menu');
menu.innerHTML = `<button data-m="new">New blank graph</button><button data-m="open">Open graph file…  <span style="margin-left:auto;color:#999;font-size:12px">Ctrl+O</span></button><button data-m="save">Save graph file  <span style="margin-left:auto;color:#999;font-size:12px">Ctrl+S</span></button><hr><h4>Examples</h4>` + EXAMPLES.slice(1).map((e, i) => `<button data-i="${i + 1}">${esc(e.name)}</button>`).join('');
menu.querySelectorAll('button').forEach(b => b.onclick = () => { menu.hidden = true; if (b.dataset.i) loadExample(EXAMPLES[+b.dataset.i]); else if (b.dataset.m === 'new') loadExample(EXAMPLES[0]); else if (b.dataset.m === 'open') $('#fileIn').click(); else saveFile(); });
$('#menuBtn').onclick = () => { menu.hidden = !menu.hidden; };
$('#help').innerHTML = `<b>Typing math</b><br>
^ exponent · / fraction · sqrt √ · pi π · theta θ<br>
int ∫ · sum Σ · prod Π · d/dx derivative · f'(x)<br>
[1...10] list · L[2] index · L[L&gt;3] filter<br>
{x&lt;0: −x, x} piecewise · y=x² {x&gt;0} restriction<br>
y₁ ~ mx₁ + b regression · " starts a note<br><br>
<b>Editing</b><br>
Select text and type ( or ) to wrap it in brackets<br>
Enter new row · Backspace on empty row deletes<br>
↑ ↓ move between rows · drag the number to reorder<br>
Right-click or hold a colour circle for style<br>
Ctrl+Z / Ctrl+Y undo/redo · Ctrl+S save · Ctrl+O open<br><br>
<b>Graph</b><br>
Drag to pan · scroll or pinch to zoom<br>
Click a curve to trace it and see key points`;
$('#helpBtn').onclick = () => { const h = $('#help'); h.hidden = !h.hidden; };

/* ======================= boot ======================= */
if (!load()) state.rows = [newExpr()];
titleEl.value = state.title; applySettings();
analyze(); buildList(); resize(); commit();
if (state.rows.length === 1 && !state.rows[0].latex) setTimeout(() => focusRow(state.rows[0]), 60);
window.__gc = { state, results: () => results, items: () => items, refresh, V, E, loadExample, EXAMPLES };
}
