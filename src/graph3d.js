/* Graph3D — a Desmos-3D-style renderer built on three.js (window.THREE).
   Math coordinates are mapped into a world cube [-S,S]^3; everything is clipped to it. */
(function (root) {
'use strict';
const T = root.THREE;
const S = 5; // half-size of the world cube

function niceStep(range, target = 8) {
  const raw = range / target, p = Math.pow(10, Math.floor(Math.log10(raw)));
  for (const m of [1, 2, 5, 10]) if (m * p >= raw * 0.999) return m * p;
  return 10 * p;
}
function fmtTick(v, step) {
  if (Math.abs(v) < step * 1e-6) return '0';
  const a = Math.abs(v);
  if (a >= 1e6 || a < 1e-4) return v.toExponential(1).replace('-', '−');
  const d = Math.max(0, -Math.floor(Math.log10(step) + 1e-9));
  return Number(v.toFixed(d)).toString().replace('-', '−');
}
function fmtC(v) {
  if (!isFinite(v)) return 'undefined';
  const a = Math.abs(v); if (a < 1e-10) return '0';
  if (a >= 1e6 || a < 1e-4) return v.toExponential(3).replace(/\.?0+e/, 'e').replace('-', '−');
  const d = Math.max(0, 3 - Math.floor(Math.log10(a)));
  return Number(v.toFixed(d)).toString().replace('-', '−');
}
const fin = Number.isFinite;

class Graph3D {
  constructor(container) {
    this.el = container;
    if (getComputedStyle(container).position === 'static') container.style.position = 'relative';
    this.renderer = new T.WebGLRenderer({ antialias: true, alpha: false, preserveDrawingBuffer: true });
    this.renderer.setClearColor(0xffffff, 1);
    this.renderer.localClippingEnabled = true;
    this.renderer.sortObjects = true;
    const cv = this.canvas = this.renderer.domElement;
    cv.style.cssText = 'position:absolute;inset:0;width:100%;height:100%;display:block;touch-action:none;outline:none';
    container.appendChild(cv);
    this.overlay = document.createElement('div');
    this.overlay.style.cssText = 'position:absolute;inset:0;pointer-events:none;overflow:hidden;font:13px Arial,Helvetica,sans-serif;color:#000;user-select:none';
    container.appendChild(this.overlay);
    this.hoverLabel = document.createElement('div');
    this.hoverLabel.style.cssText = 'position:absolute;font:15px Arial,sans-serif;color:#000;text-shadow:0 0 3px #fff,0 0 3px #fff,0 0 3px #fff,0 0 4px #fff;white-space:nowrap;display:none';
    this.overlay.appendChild(this.hoverLabel);
    this.hoverDot = document.createElement('div');
    this.hoverDot.style.cssText = 'position:absolute;width:11px;height:11px;margin:-5.5px 0 0 -5.5px;border-radius:50%;border:2px solid #fff;display:none;box-shadow:0 0 1px rgba(0,0,0,.4)';
    this.overlay.appendChild(this.hoverDot);

    this.scene = new T.Scene();
    this.pcam = new T.PerspectiveCamera(24, 1, 0.1, 2000); this.pcam.up.set(0, 0, 1);
    this.ocam = new T.OrthographicCamera(-1, 1, 1, -1, 0.1, 2000); this.ocam.up.set(0, 0, 1);
    this.camera = this.pcam;
    this.scene.add(new T.AmbientLight(0xffffff, 0.5));
    this.rig = new T.Group(); this.scene.add(this.rig);
    const key = new T.DirectionalLight(0xffffff, 0.56); key.position.set(-0.5, 0.9, 1.0); this.rig.add(key); this.rig.add(key.target);
    const fill = new T.DirectionalLight(0xffffff, 0.16); fill.position.set(0.8, -0.3, 0.6); this.rig.add(fill); this.rig.add(fill.target);
    this.clip = [new T.Plane(new T.Vector3(1, 0, 0), S + 1e-3), new T.Plane(new T.Vector3(-1, 0, 0), S + 1e-3), new T.Plane(new T.Vector3(0, 1, 0), S + 1e-3),
      new T.Plane(new T.Vector3(0, -1, 0), S + 1e-3), new T.Plane(new T.Vector3(0, 0, 1), S + 1e-3), new T.Plane(new T.Vector3(0, 0, -1), S + 1e-3)];

    this.frame = new T.Group(); this.scene.add(this.frame);   // box, grid, axes
    this.content = new T.Group(); this.scene.add(this.content); // items
    this.bounds = { xmin: -5, xmax: 5, ymin: -5, ymax: 5, zmin: -5, zmax: 5 };
    this.settings = { axes: true, grid: true, box: true, nums: true, labels: true, projector: false, gridType: 'cartesian', mesh: false, perspective: 0.35 };
    this.items = []; this.objs = new Map();
    this.yaw = -0.62; this.pitch = 0.36; this.halfH = 7;
    this.dirtyFrame = true; this.dirtyItems = true; this.pending = false;
    this.labels = []; this._hoverCb = null;
    this.dotTex = this._makeDotTexture();
    this._bindEvents();
    this.ro = new ResizeObserver(() => this.resize()); this.ro.observe(container);
    this.resize();
  }
  /* ---------- coordinate mapping ---------- */
  _h() { const b = this.bounds; return [(b.xmax - b.xmin) / 2, (b.ymax - b.ymin) / 2, (b.zmax - b.zmin) / 2]; }
  _c() { const b = this.bounds; return [(b.xmax + b.xmin) / 2, (b.ymax + b.ymin) / 2, (b.zmax + b.zmin) / 2]; }
  toWorld(x, y, z) { const b = this.bounds; return [((x - b.xmin) / (b.xmax - b.xmin) * 2 - 1) * S, ((y - b.ymin) / (b.ymax - b.ymin) * 2 - 1) * S, ((z - b.zmin) / (b.zmax - b.zmin) * 2 - 1) * S]; }
  toMath(p) { const b = this.bounds; return [b.xmin + (p.x / S + 1) / 2 * (b.xmax - b.xmin), b.ymin + (p.y / S + 1) / 2 * (b.ymax - b.ymin), b.zmin + (p.z / S + 1) / 2 * (b.zmax - b.zmin)]; }
  /* ---------- public API ---------- */
  setItems(items) { this.items = items || []; this.dirtyItems = true; this.requestRender(); }
  setSettings(s) { Object.assign(this.settings, s || {}); this._fit(); this.dirtyFrame = true; this.dirtyItems = true; this.requestRender(); }
  getBounds() { return { ...this.bounds }; }
  setBounds(b) { Object.assign(this.bounds, b); this.dirtyFrame = true; this.dirtyItems = true; this.requestRender(); }
  zoomBy(f) {
    const b = this.bounds, c = this._c(), h = this._h();
    const k = 1 / f;
    this.setBounds({ xmin: c[0] - h[0] * k, xmax: c[0] + h[0] * k, ymin: c[1] - h[1] * k, ymax: c[1] + h[1] * k, zmin: c[2] - h[2] * k, zmax: c[2] + h[2] * k });
  }
  resetView() {
    this.yaw = -0.62; this.pitch = 0.36;
    this.setBounds({ xmin: -5, xmax: 5, ymin: -5, ymax: 5, zmin: -5, zmax: 5 });
  }
  invalidate() { this.dirtyItems = true; this.requestRender(); }
  onHover(cb) { this._hoverCb = cb; }
  render() { this._render(); }
  requestRender() { if (this.pending) return; this.pending = true; requestAnimationFrame(() => { this.pending = false; this._render(); }); }
  resize() {
    const r = this.el.getBoundingClientRect();
    this.W = Math.max(1, r.width); this.H = Math.max(1, r.height);
    this.renderer.setPixelRatio(window.devicePixelRatio || 1);
    this.renderer.setSize(this.W, this.H, false);
    this._fit();
    this.requestRender();
  }
  _fit() {
    // frame the cube (seen from the default orientation) to fill ~85% of the view height
    const asp = this.W / this.H, y = -0.62, p = 0.36;
    const back = new T.Vector3(Math.cos(p) * Math.cos(y), Math.cos(p) * Math.sin(y), Math.sin(p));
    const right = new T.Vector3(0, 0, 1).cross(back).normalize(), up = back.clone().cross(right).normalize();
    let mu = 0, mr = 0;
    for (const a of [-S, S]) for (const b of [-S, S]) for (const c of [-S, S]) { const v = new T.Vector3(a, b, c); mu = Math.max(mu, Math.abs(v.dot(up))); mr = Math.max(mr, Math.abs(v.dot(right))); }
    this.halfH = Math.max(mu, mr / asp * 1.08) / 0.85;
    const per = this.settings.perspective == null ? 0.35 : this.settings.perspective;
    if (per < 0.02) { this.camera = this.ocam; const o = this.ocam; o.left = -this.halfH * asp; o.right = this.halfH * asp; o.top = this.halfH; o.bottom = -this.halfH; this.dist = 200; }
    else { this.camera = this.pcam; this.pcam.fov = 3 + 57 * per; this.pcam.aspect = asp; this.dist = this.halfH / Math.tan(this.pcam.fov * Math.PI / 360) + S * 0.6; }
    this.camera.near = 0.1; this.camera.far = this.dist + 100;
    this.camera.updateProjectionMatrix();
    this.dirtyFrame = true;
  }
  dispose() {
    this.ro.disconnect(); this._unbind && this._unbind();
    for (const o of this.objs.values()) this._disposeObj(o);
    this._disposeObj(this.frame);
    this.renderer.dispose(); this.canvas.remove(); this.overlay.remove();
  }
  /* ---------- events ---------- */
  _bindEvents() {
    const cv = this.canvas, ptrs = new Map(); let mode = null, last = null, pinch = null;
    const down = e => {
      cv.setPointerCapture(e.pointerId); ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (ptrs.size === 2) { const [a, b] = [...ptrs.values()]; pinch = Math.hypot(a.x - b.x, a.y - b.y); mode = 'pinch'; return; }
      mode = (e.shiftKey || e.button === 2) ? 'pan' : 'rot'; last = { x: e.clientX, y: e.clientY };
      this._hideHover();
    };
    const move = e => {
      if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (mode === 'pinch' && ptrs.size === 2) { const [a, b] = [...ptrs.values()], d = Math.hypot(a.x - b.x, a.y - b.y); this.zoomBy(d / pinch); pinch = d; return; }
      if (mode === 'rot') {
        const dx = e.clientX - last.x, dy = e.clientY - last.y; last = { x: e.clientX, y: e.clientY };
        this.yaw -= dx * 0.008; this.pitch = Math.max(-1.45, Math.min(1.45, this.pitch + dy * 0.008));
        this.requestRender(); return;
      }
      if (mode === 'pan') {
        const dx = e.clientX - last.x, dy = e.clientY - last.y; last = { x: e.clientX, y: e.clientY };
        // move box centre opposite to the drag in the camera plane
        const cam = this.camera; cam.updateMatrixWorld();
        const right = new T.Vector3().setFromMatrixColumn(cam.matrixWorld, 0), up = new T.Vector3().setFromMatrixColumn(cam.matrixWorld, 1);
        const k = 2 * this.halfH / this.H;
        const w = right.multiplyScalar(-dx * k).add(up.multiplyScalar(dy * k));
        const h = this._h(), b = this.bounds;
        const d = [w.x / S * h[0], w.y / S * h[1], w.z / S * h[2]];
        this.setBounds({ xmin: b.xmin + d[0], xmax: b.xmax + d[0], ymin: b.ymin + d[1], ymax: b.ymax + d[1], zmin: b.zmin + d[2], zmax: b.zmax + d[2] });
        return;
      }
      if (!ptrs.size) this._hover(e);
    };
    const up = e => { ptrs.delete(e.pointerId); if (ptrs.size < 2 && mode === 'pinch') mode = null; if (!ptrs.size) mode = null; };
    const wheel = e => { e.preventDefault(); const k = e.deltaMode === 1 ? 0.05 : e.deltaMode === 2 ? 1 : 0.0022; this.zoomBy(Math.exp(-e.deltaY * k)); };
    const ctx = e => e.preventDefault();
    const leave = () => this._hideHover();
    cv.addEventListener('pointerdown', down); cv.addEventListener('pointermove', move); cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up);
    cv.addEventListener('wheel', wheel, { passive: false }); cv.addEventListener('contextmenu', ctx); cv.addEventListener('pointerleave', leave);
    this._unbind = () => { cv.removeEventListener('pointerdown', down); cv.removeEventListener('pointermove', move); cv.removeEventListener('pointerup', up); cv.removeEventListener('pointercancel', up); cv.removeEventListener('wheel', wheel); cv.removeEventListener('contextmenu', ctx); cv.removeEventListener('pointerleave', leave); };
  }
  _hideHover() { this.hoverLabel.style.display = 'none'; this.hoverDot.style.display = 'none'; if (this._hoverCb) this._hoverCb(null); }
  _hover(e) {
    const r = this.canvas.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
    const ray = new T.Raycaster(); ray.params.Points = { threshold: 0.12 }; ray.params.Line = { threshold: 0.1 };
    ray.setFromCamera(new T.Vector2(px / this.W * 2 - 1, -(py / this.H) * 2 + 1), this.camera);
    const targets = []; for (const o of this.objs.values()) o.traverse(c => { if (c.userData.pick) targets.push(c); });
    const hits = ray.intersectObjects(targets, false).filter(h => Math.abs(h.point.x) <= S + 1e-6 && Math.abs(h.point.y) <= S + 1e-6 && Math.abs(h.point.z) <= S + 1e-6);
    if (!hits.length) { this._hideHover(); return; }
    const h = hits[0], id = h.object.userData.id;
    let p = h.point.clone();
    if (h.object.isPoints && h.index != null) { const a = h.object.geometry.attributes.position; p = new T.Vector3(a.getX(h.index), a.getY(h.index), a.getZ(h.index)); }
    const m = this.toMath(p), hh = this._h();
    for (let i = 0; i < 3; i++) if (Math.abs(m[i]) < hh[i] * 1e-6) m[i] = 0;
    const sp = p.clone().project(this.camera), sx = (sp.x + 1) / 2 * this.W, sy = (1 - sp.y) / 2 * this.H;
    this.hoverDot.style.display = 'block'; this.hoverDot.style.left = sx + 'px'; this.hoverDot.style.top = sy + 'px'; this.hoverDot.style.background = h.object.userData.color || '#333';
    this.hoverLabel.textContent = `(${fmtC(m[0])}, ${fmtC(m[1])}, ${fmtC(m[2])})`;
    this.hoverLabel.style.display = 'block';
    const lw = this.hoverLabel.offsetWidth;
    this.hoverLabel.style.left = (sx + 12 + lw > this.W ? sx - 12 - lw : sx + 12) + 'px'; this.hoverLabel.style.top = (sy - 26) + 'px';
    if (this._hoverCb) this._hoverCb({ id, point: m });
  }
  /* ---------- frame: box, grid, axes, labels ---------- */
  _disposeObj(o) { o.traverse(c => { if (c.geometry) c.geometry.dispose(); if (c.material) { (Array.isArray(c.material) ? c.material : [c.material]).forEach(m => { if (m.map && m.map !== this.dotTex) m.map.dispose(); m.dispose(); }); } }); if (o.parent) o.parent.remove(o); }
  _lineMat(color, opacity = 1) { return new T.LineBasicMaterial({ color, transparent: opacity < 1, opacity, clippingPlanes: this.clip, depthWrite: opacity >= 1 }); }
  _buildFrame() {
    for (const c of [...this.frame.children]) this._disposeObj(c);
    for (const l of this.labels) l.el.remove(); this.labels = [];
    const st = this.settings, b = this.bounds, PJ = st.projector ? 1.6 : 1;
    if (st.box) {
      const g = new T.BufferGeometry(), v = [];
      const C = [[-S, -S, -S], [S, -S, -S], [S, S, -S], [-S, S, -S], [-S, -S, S], [S, -S, S], [S, S, S], [-S, S, S]];
      for (const [i, j] of [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]]) v.push(...C[i], ...C[j]);
      g.setAttribute('position', new T.Float32BufferAttribute(v, 3));
      this.frame.add(new T.LineSegments(g, new T.LineBasicMaterial({ color: 0xbbbbbb })));
    }
    // major step: ~5 per box; labels every other major step
    const stp = r => niceStep(r, 5);
    const sx = stp(b.xmax - b.xmin), sy = stp(b.ymax - b.ymin), sz = stp(b.zmax - b.zmin);
    const z0 = (b.zmin <= 0 && b.zmax >= 0) ? 0 : b.zmin;
    if (st.grid) {
      const major = [], minor = [];
      if (st.gridType === 'polar') {
        const rmax = Math.max(Math.hypot(b.xmin, b.ymin), Math.hypot(b.xmax, b.ymin), Math.hypot(b.xmin, b.ymax), Math.hypot(b.xmax, b.ymax));
        const rs = Math.max(sx, sy) / 2, N = 160;
        for (let k = 1; k * rs <= rmax && k < 400; k++) {
          const r = k * rs, arr = k % 2 === 0 ? major : minor;
          for (let i = 0; i < N; i++) { const a0 = i / N * 2 * Math.PI, a1 = (i + 1) / N * 2 * Math.PI; arr.push(...this.toWorld(r * Math.cos(a0), r * Math.sin(a0), z0), ...this.toWorld(r * Math.cos(a1), r * Math.sin(a1), z0)); }
        }
        for (let i = 0; i < 24; i++) { const a = i / 24 * 2 * Math.PI; (i % 2 ? minor : major).push(...this.toWorld(0, 0, z0), ...this.toWorld(rmax * Math.cos(a), rmax * Math.sin(a), z0)); }
      } else {
        const mx = sx / 2, my = sy / 2;
        for (let k = Math.ceil(b.xmin / mx - 1e-9); k * mx <= b.xmax + 1e-9; k++) { const x = k * mx; (k % 2 === 0 ? major : minor).push(...this.toWorld(x, b.ymin, z0), ...this.toWorld(x, b.ymax, z0)); }
        for (let k = Math.ceil(b.ymin / my - 1e-9); k * my <= b.ymax + 1e-9; k++) { const y = k * my; (k % 2 === 0 ? major : minor).push(...this.toWorld(b.xmin, y, z0), ...this.toWorld(b.xmax, y, z0)); }
      }
      const add = (v, col, op, dashed, overlay) => {
        if (!v.length) return;
        const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(v, 3));
        const m = dashed ? new T.LineDashedMaterial({ color: col, dashSize: 0.16, gapSize: 0.1, transparent: true, opacity: op, clippingPlanes: this.clip, depthWrite: false })
                         : new T.LineBasicMaterial({ color: col, transparent: true, opacity: op, clippingPlanes: this.clip, depthWrite: false });
        if (overlay) { m.depthTest = false; }
        const l = new T.LineSegments(g, m); if (dashed) l.computeLineDistances(); l.renderOrder = overlay ? 20 : -2; this.frame.add(l);
      };
      add(minor, 0x000000, 0.08); add(major, 0x000000, 0.22, true);
      // faint pass on top so the grid shows through surfaces, like Desmos 3D
      add(minor, 0x000000, 0.025, false, true); add(major, 0x000000, 0.06, true, true);
    }
    const yAx = (b.ymin <= 0 && b.ymax >= 0) ? 0 : b.ymin, xAx = (b.xmin <= 0 && b.xmax >= 0) ? 0 : b.xmin;
    if (st.axes) {
      const r = 0.026 * PJ, mat = new T.MeshBasicMaterial({ color: 0x999999, clippingPlanes: this.clip });
      const headL = 0.34 * PJ, headR = 0.11 * PJ, upv = new T.Vector3(0, 1, 0);
      const axis = (p, q) => {
        const a = new T.Vector3(...p), c = new T.Vector3(...q), len = a.distanceTo(c); if (len < 1e-9) return;
        const dir = c.clone().sub(a).normalize(), sl = Math.max(1e-6, len - headL);
        const m = new T.Mesh(new T.CylinderGeometry(r, r, sl, 10, 1, true), mat);
        m.position.copy(a.clone().add(dir.clone().multiplyScalar(sl / 2))); m.quaternion.setFromUnitVectors(upv, dir); this.frame.add(m);
        const cone = new T.Mesh(new T.ConeGeometry(headR, headL, 16), mat);
        cone.position.copy(c.clone().sub(dir.clone().multiplyScalar(headL / 2))); cone.quaternion.setFromUnitVectors(upv, dir); this.frame.add(cone);
      };
      const inZ = b.zmin <= 0 && b.zmax >= 0;
      if (yAx === 0 && inZ) axis(this.toWorld(b.xmin, 0, 0), this.toWorld(b.xmax, 0, 0));
      if (xAx === 0 && inZ) axis(this.toWorld(0, b.ymin, 0), this.toWorld(0, b.ymax, 0));
      if (xAx === 0 && yAx === 0) axis(this.toWorld(0, 0, b.zmin), this.toWorld(0, 0, b.zmax));
    }
    const fs = st.projector ? 15 : 11, afs = st.projector ? 28 : 22;
    const lab = (text, mp, kind) => {
      const el = document.createElement('div'); el.textContent = text; el.dataset.kind = kind || 'num';
      el.style.cssText = `position:absolute;white-space:nowrap;font:${kind === 'ax' ? `bold ${afs}px Arial,Helvetica,sans-serif;color:#888` : `${fs}px Arial,Helvetica,sans-serif;color:#555`};text-shadow:0 0 2px #fff,0 0 2px #fff,0 0 3px #fff;transform:translate(-50%,-50%)`;
      this.overlay.insertBefore(el, this.hoverLabel); this.labels.push({ el, w: new T.Vector3(...this.toWorld(...mp)), kind: kind || 'num' });
    };
    if (st.nums && st.axes) {
      const ticks = (lo, hi, step, f) => {
        const pick = L => { const out = []; for (let k = Math.ceil(lo / L - 1e-9); k * L <= hi + 1e-9; k++) { const v = k * L; if (Math.abs(v) < step * 1e-6) continue; if (Math.abs(v - hi) < step * 0.4 || Math.abs(v - lo) < step * 0.05) continue; out.push(v); } return out; };
        let vs = pick(step * 2); if (vs.length < 2) vs = pick(step);
        for (const v of vs) f(v, fmtTick(v, step));
      };
      ticks(b.xmin, b.xmax, sx, (v, t) => lab(t, [v, yAx, z0], 'nx'));
      ticks(b.ymin, b.ymax, sy, (v, t) => lab(t, [xAx, v, z0], 'ny'));
      ticks(b.zmin, b.zmax, sz, (v, t) => lab(t, [xAx, yAx, v], 'nz'));
    }
    if (st.labels && st.axes) {
      const AN = this.settings.axisNames || ['x', 'y', 'z'];
      lab(AN[0], [b.xmax + (b.xmax - b.xmin) * 0.07, yAx, z0], 'ax');
      lab(AN[1], [xAx, b.ymax + (b.ymax - b.ymin) * 0.07, z0], 'ax');
      lab(AN[2], [xAx, yAx, b.zmax + (b.zmax - b.zmin) * 0.07], 'ax');
    }
  }
  _placeLabels() {
    const v = new T.Vector3(), cam = this.camera;
    for (const l of this.labels) {
      v.copy(l.w).project(cam);
      const x = (v.x + 1) / 2 * this.W, y = (1 - v.y) / 2 * this.H;
      const off = l.kind === 'nz' ? [-12, 0] : l.kind === 'ax' ? [0, 0] : [0, 11];
      l.el.style.left = (x + off[0]) + 'px'; l.el.style.top = (y + off[1]) + 'px';
      l.el.style.display = (v.z > 1 || v.z < -1) ? 'none' : 'block';
    }
  }
  /* ---------- items ---------- */
  _makeDotTexture() {
    const c = document.createElement('canvas'); c.width = c.height = 64; const g = c.getContext('2d');
    g.beginPath(); g.arc(32, 32, 30, 0, Math.PI * 2); g.fillStyle = '#fff'; g.fill();
    const t = new T.CanvasTexture(c); return t;
  }
  _buildItems() {
    // objects are reused when an item's signature (formula, inputs, style, resolution) is unchanged
    const old = this.objs;
    const bk = JSON.stringify(this.bounds) + JSON.stringify(this.settings);
    if (this._boundsKey !== bk) { this._boundsKey = bk; for (const o of old.values()) this._disposeObj(o); old.clear(); }
    this.objs = new Map();
    for (const it of this.items) {
      if (!it || it.hidden) continue;
      if (it.sig && old.has(it.sig)) { const o = old.get(it.sig); old.delete(it.sig); this.objs.set(it.sig, o); continue; }
      let obj = null;
      try {
        switch (it.type) {
          case 'surface': obj = this._surfaceExplicit(it); break;
          case 'paramSurface': obj = this._surfaceParam(it); break;
          case 'implicit': obj = this._surfaceImplicit(it); break;
          case 'curve': obj = this._curve(it); break;
          case 'points': obj = this._points(it); break;
          case 'vectors': obj = this._vectors(it); break;
          case 'segments': obj = this._segments(it); break;
        }
      } catch (e) { obj = null; if (root.console) console.warn('Graph3D item failed', it.id, e); }
      if (obj) { obj.traverse(c => { c.userData.id = it.id; c.userData.color = it.color; }); this.content.add(obj); this.objs.set(it.sig || (it.id + ':' + this.objs.size), obj); }
    }
    for (const o of old.values()) this._disposeObj(o);
  }
  _surfMat(it, back, vc) {
    const op = it.opacity == null ? 1 : it.opacity;
    const col = vc ? new T.Color(1, 1, 1) : new T.Color(it.color || '#c74440'); if (back) col.multiplyScalar(0.38);
    return new T.MeshPhongMaterial({ color: col, vertexColors: !!vc, shininess: back ? 10 : 34, specular: back ? 0x0a0a0a : 0x2e2e2e, side: back ? T.BackSide : T.FrontSide, transparent: op < 1, opacity: op, depthWrite: op >= 0.6, clippingPlanes: this.clip, polygonOffset: true, polygonOffsetFactor: 1, polygonOffsetUnits: 1 });
  }
  _twoSided(geo, it, vc) {
    const grp = new T.Group();
    const f = new T.Mesh(geo, this._surfMat(it, false, vc)); f.userData.pick = true;
    const b = new T.Mesh(geo, this._surfMat(it, true, vc)); b.userData.pick = true;
    grp.add(b, f); return grp;
  }
  _meshLineMat(it) { const col = new T.Color(it.color || '#c74440').multiplyScalar(0.45); return this._lineMat(col, it.selected ? 0.55 : 0.28); }
  // grid of world points P[i][j] (or null) -> mesh with optional mesh lines
  _gridMesh(it, P, nu, nv, lines, orient, cols) {
    const pos = new Float32Array((nu + 1) * (nv + 1) * 3), idx = [], ok = new Uint8Array((nu + 1) * (nv + 1));
    for (let i = 0; i <= nu; i++) for (let j = 0; j <= nv; j++) {
      const k = i * (nv + 1) + j, p = P[k];
      if (p && fin(p[0]) && fin(p[1]) && fin(p[2])) { pos[3 * k] = p[0]; pos[3 * k + 1] = p[1]; pos[3 * k + 2] = p[2]; ok[k] = 1; }
    }
    const lim = 40 * S, far = k => Math.abs(pos[3 * k]) > lim || Math.abs(pos[3 * k + 1]) > lim || Math.abs(pos[3 * k + 2]) > lim;
    for (let i = 0; i < nu; i++) for (let j = 0; j < nv; j++) {
      const a = i * (nv + 1) + j, b = a + 1, c = a + nv + 1, d = c + 1;
      if (ok[a] && ok[b] && ok[c] && !(far(a) && far(b) && far(c))) idx.push(a, c, b);
      if (ok[b] && ok[c] && ok[d] && !(far(b) && far(c) && far(d))) idx.push(b, c, d);
    }
    if (orient && idx.length) {
      let cx = 0, cy = 0, cz = 0, n = 0;
      for (let k = 0; k < ok.length; k++) if (ok[k] && !far(k)) { cx += pos[3 * k]; cy += pos[3 * k + 1]; cz += pos[3 * k + 2]; n++; }
      cx /= n || 1; cy /= n || 1; cz /= n || 1; let sum = 0;
      for (let t = 0; t < idx.length; t += 3) {
        const A = 3 * idx[t], B = 3 * idx[t + 1], C = 3 * idx[t + 2];
        const e1 = [pos[B] - pos[A], pos[B + 1] - pos[A + 1], pos[B + 2] - pos[A + 2]], e2 = [pos[C] - pos[A], pos[C + 1] - pos[A + 1], pos[C + 2] - pos[A + 2]];
        const cr = [e1[1] * e2[2] - e1[2] * e2[1], e1[2] * e2[0] - e1[0] * e2[2], e1[0] * e2[1] - e1[1] * e2[0]];
        sum += cr[0] * (pos[A] - cx) + cr[1] * (pos[A + 1] - cy) + cr[2] * (pos[A + 2] - cz);
      }
      if (sum < 0) for (let t = 0; t < idx.length; t += 3) { const tmp = idx[t + 1]; idx[t + 1] = idx[t + 2]; idx[t + 2] = tmp; }
    }
    const g = new T.BufferGeometry();
    g.setAttribute('position', new T.BufferAttribute(pos, 3)); g.setIndex(idx); g.computeVertexNormals();
    if (cols) g.setAttribute('color', new T.BufferAttribute(cols, 3));
    const grp = this._twoSided(g, it, !!cols);
    if (this.settings.mesh && lines) {
      const v = [], step = Math.max(1, Math.round(nu / 16)), stepv = Math.max(1, Math.round(nv / 16));
      const seg = (k1, k2) => { if (ok[k1] && ok[k2] && !(far(k1) || far(k2))) v.push(pos[3 * k1], pos[3 * k1 + 1], pos[3 * k1 + 2], pos[3 * k2], pos[3 * k2 + 1], pos[3 * k2 + 2]); };
      for (let i = 0; i <= nu; i += step) for (let j = 0; j < nv; j++) seg(i * (nv + 1) + j, i * (nv + 1) + j + 1);
      for (let j = 0; j <= nv; j += stepv) for (let i = 0; i < nu; i++) seg(i * (nv + 1) + j, (i + 1) * (nv + 1) + j);
      if (v.length) { const lg = new T.BufferGeometry(); lg.setAttribute('position', new T.Float32BufferAttribute(v, 3)); const ls = new T.LineSegments(lg, this._meshLineMat(it)); grp.add(ls); }
    }
    return grp;
  }
  _surfaceExplicit(it) {
    const b = this.bounds, ax = it.axis || 'z', n = it.res || 96;
    const [ar, br] = ax === 'z' ? [[b.xmin, b.xmax], [b.ymin, b.ymax]] : ax === 'x' ? [[b.ymin, b.ymax], [b.zmin, b.zmax]] : [[b.xmin, b.xmax], [b.zmin, b.zmax]];
    const [cr] = ax === 'z' ? [[b.zmin, b.zmax]] : ax === 'x' ? [[b.xmin, b.xmax]] : [[b.ymin, b.ymax]];
    const span = cr[1] - cr[0], P = new Array((n + 1) * (n + 1)), cols = it.colorFn ? new Float32Array((n + 1) * (n + 1) * 3) : null;
    for (let i = 0; i <= n; i++) {
      const a = ar[0] + (ar[1] - ar[0]) * i / n;
      for (let j = 0; j <= n; j++) {
        const c = br[0] + (br[1] - br[0]) * j / n;
        let v = it.f(a, c);
        if (!fin(v)) { P[i * (n + 1) + j] = null; continue; }
        if (cols) { const rgb = it.colorFn(a, c), k = 3 * (i * (n + 1) + j); cols[k] = rgb[0]; cols[k + 1] = rgb[1]; cols[k + 2] = rgb[2]; }
        v = Math.max(cr[0] - 20 * span, Math.min(cr[1] + 20 * span, v));
        P[i * (n + 1) + j] = ax === 'z' ? this.toWorld(a, c, v) : ax === 'x' ? this.toWorld(v, a, c) : this.toWorld(a, v, c);
      }
    }
    return this._gridMesh(it, P, n, n, true, false, cols);
  }
  _surfaceParam(it) {
    const nu = it.nu || 90, nv = it.nv || 90, [u0, u1] = it.u || [0, 1], [v0, v1] = it.v || [0, 1], P = new Array((nu + 1) * (nv + 1));
    for (let i = 0; i <= nu; i++) { const u = u0 + (u1 - u0) * i / nu; for (let j = 0; j <= nv; j++) { const v = v0 + (v1 - v0) * j / nv; const p = it.f(u, v); P[i * (nv + 1) + j] = p && fin(p[0]) && fin(p[1]) && fin(p[2]) ? this.toWorld(p[0], p[1], p[2]) : null; } }
    return this._gridMesh(it, P, nu, nv, true, true);
  }
  _surfaceImplicit(it) {
    const b = this.bounds, n = it.res || 48, g = it.g;
    const nx = n, ny = n, nz = n;
    const X = i => b.xmin + (b.xmax - b.xmin) * i / nx, Y = j => b.ymin + (b.ymax - b.ymin) * j / ny, Z = k => b.zmin + (b.zmax - b.zmin) * k / nz;
    const val = new Float64Array((nx + 1) * (ny + 1) * (nz + 1)), id = (i, j, k) => (i * (ny + 1) + j) * (nz + 1) + k;
    const Xs = new Float64Array(nx + 1).map((_, i) => X(i)), Ys = new Float64Array(ny + 1).map((_, j) => Y(j)), Zs = new Float64Array(nz + 1).map((_, k) => Z(k));
    for (let i = 0; i <= nx; i++) { const x = Xs[i]; for (let j = 0; j <= ny; j++) { const y = Ys[j], base = (i * (ny + 1) + j) * (nz + 1); for (let k = 0; k <= nz; k++) val[base + k] = g(x, y, Zs[k]); } }
    const pos = [], nrm = [];
    const hx = (b.xmax - b.xmin) / nx, hy = (b.ymax - b.ymin) / ny, hz = (b.zmax - b.zmin) / nz, H = this._h();
    // gradient at grid points by central differences, trilinearly interpolated at vertices
    const gv = (i, j, k) => { i = Math.max(0, Math.min(nx, i)); j = Math.max(0, Math.min(ny, j)); k = Math.max(0, Math.min(nz, k)); const v = val[id(i, j, k)]; return fin(v) ? v : 0; };
    const grad = new Float32Array(val.length * 3);
    for (let i = 0; i <= nx; i++) for (let j = 0; j <= ny; j++) for (let k = 0; k <= nz; k++) {
      const q = id(i, j, k) * 3;
      grad[q] = (gv(i + 1, j, k) - gv(i - 1, j, k)) / ((Math.min(nx, i + 1) - Math.max(0, i - 1)) * hx) * H[0];
      grad[q + 1] = (gv(i, j + 1, k) - gv(i, j - 1, k)) / ((Math.min(ny, j + 1) - Math.max(0, j - 1)) * hy) * H[1];
      grad[q + 2] = (gv(i, j, k + 1) - gv(i, j, k - 1)) / ((Math.min(nz, k + 1) - Math.max(0, k - 1)) * hz) * H[2];
    }
    const nrmAt = (p) => {
      const fx = Math.max(0, Math.min(nx - 1e-9, (p[0] - b.xmin) / hx)), fy = Math.max(0, Math.min(ny - 1e-9, (p[1] - b.ymin) / hy)), fz = Math.max(0, Math.min(nz - 1e-9, (p[2] - b.zmin) / hz));
      const i = Math.floor(fx), j = Math.floor(fy), k = Math.floor(fz), u = fx - i, v = fy - j, w = fz - k;
      let gx = 0, gy = 0, gz = 0;
      for (let c = 0; c < 8; c++) {
        const di = c & 1, dj = (c >> 1) & 1, dk = (c >> 2) & 1, wt = (di ? u : 1 - u) * (dj ? v : 1 - v) * (dk ? w : 1 - w);
        if (!wt) continue; const q = id(Math.min(nx, i + di), Math.min(ny, j + dj), Math.min(nz, k + dk)) * 3;
        gx += wt * grad[q]; gy += wt * grad[q + 1]; gz += wt * grad[q + 2];
      }
      const L = Math.hypot(gx, gy, gz) || 1; return [gx / L, gy / L, gz / L];
    };
    // vertices are shared between triangles (keyed by grid edge), so each is placed and shaded once
    const TOT = val.length, vmap = new Map(), idx = [], wpos = pos, wn = nrm;
    const vert = (ga, gb, a, c) => {
      const key = ga < gb ? ga * TOT + gb : gb * TOT + ga; let vi = vmap.get(key);
      if (vi === undefined) {
        const t2 = cv[a] / (cv[a] - cv[c]), p = [cp[a][0] + (cp[c][0] - cp[a][0]) * t2, cp[a][1] + (cp[c][1] - cp[a][1]) * t2, cp[a][2] + (cp[c][2] - cp[a][2]) * t2];
        const w = this.toWorld(p[0], p[1], p[2]), n = nrmAt(p); vi = wpos.length / 3;
        wpos.push(w[0], w[1], w[2]); wn.push(n[0], n[1], n[2]); vmap.set(key, vi);
      }
      return vi;
    };
    const tri = (i0, i1, i2) => {
      const P = wpos, Nn = wn, a3 = i0 * 3, b3 = i1 * 3, c3 = i2 * 3;
      const e1x = P[b3] - P[a3], e1y = P[b3 + 1] - P[a3 + 1], e1z = P[b3 + 2] - P[a3 + 2], e2x = P[c3] - P[a3], e2y = P[c3 + 1] - P[a3 + 1], e2z = P[c3 + 2] - P[a3 + 2];
      const crx = e1y * e2z - e1z * e2y, cry = e1z * e2x - e1x * e2z, crz = e1x * e2y - e1y * e2x;
      const flip = crx * (Nn[a3] + Nn[b3] + Nn[c3]) + cry * (Nn[a3 + 1] + Nn[b3 + 1] + Nn[c3 + 1]) + crz * (Nn[a3 + 2] + Nn[b3 + 2] + Nn[c3 + 2]) < 0;
      if (flip) idx.push(i0, i2, i1); else idx.push(i0, i1, i2);
    };
    // cube corners and 6-tetrahedra decomposition
    const CO = [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [1, 1, 1], [0, 1, 1]];
    const TETS = [[0, 5, 1, 6], [0, 1, 2, 6], [0, 2, 3, 6], [0, 3, 7, 6], [0, 7, 4, 6], [0, 4, 5, 6]];
    const cp = [], cv = new Array(8), gi = new Array(8);
    for (let i = 0; i < nx; i++) for (let j = 0; j < ny; j++) for (let k = 0; k < nz; k++) {
      let pos0 = 0, neg0 = 0, bad = false;
      for (let c = 0; c < 8; c++) { const o = CO[c]; const q = id(i + o[0], j + o[1], k + o[2]), v = val[q]; gi[c] = q; cv[c] = v; if (!fin(v)) bad = true; else if (v > 0) pos0++; else neg0++; }
      if (bad || !pos0 || !neg0) continue;
      for (let c = 0; c < 8; c++) { const o = CO[c]; cp[c] = [Xs[i + o[0]], Ys[j + o[1]], Zs[k + o[2]]]; }
      for (const t of TETS) {
        const ins = [], outs = [];
        for (const c of t) (cv[c] > 0 ? ins : outs).push(c);
        if (!ins.length || !outs.length) continue;
        const V = (a, c) => vert(gi[a], gi[c], a, c);
        if (ins.length === 1 || outs.length === 1) {
          const [one, three] = ins.length === 1 ? [ins[0], outs] : [outs[0], ins];
          tri(V(one, three[0]), V(one, three[1]), V(one, three[2]));
        } else {
          const p1 = V(ins[0], outs[0]), p2 = V(ins[0], outs[1]), p3 = V(ins[1], outs[1]), p4 = V(ins[1], outs[0]);
          tri(p1, p2, p3); tri(p1, p3, p4);
        }
      }
    }
    if (!pos.length) return null;
    const geo = new T.BufferGeometry();
    geo.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); geo.setAttribute('normal', new T.Float32BufferAttribute(nrm, 3)); geo.setIndex(idx);
    return this._twoSided(geo, it);
  }
  _tubeFrom(pts, radius, mat) {
    // pts: array of world [x,y,z]; build a tube along the polyline
    if (pts.length < 2) return null;
    const vs = pts.map(p => new T.Vector3(...p));
    class Poly extends T.Curve { getPoint(t, out = new T.Vector3()) { const f = t * (vs.length - 1), i = Math.min(vs.length - 2, Math.floor(f)), u = f - i; return out.copy(vs[i]).lerp(vs[i + 1], u); } }
    const g = new T.TubeGeometry(new Poly(), Math.min(1600, (vs.length - 1) * 2), radius, 7, false);
    const m = new T.Mesh(g, mat); m.userData.pick = true; return m;
  }
  _curve(it) {
    const [t0, t1] = it.t || [0, 1], n = it.n || 900, runs = []; let cur = [], prev = null;
    for (let i = 0; i <= n; i++) {
      const t = t0 + (t1 - t0) * i / n, p = it.f(t);
      if (!p || !fin(p[0]) || !fin(p[1]) || !fin(p[2])) { if (cur.length > 1) runs.push(cur); cur = []; prev = null; continue; }
      const w = this.toWorld(p[0], p[1], p[2]);
      if (prev && Math.hypot(w[0] - prev[0], w[1] - prev[1], w[2] - prev[2]) > 4 * S) { if (cur.length > 1) runs.push(cur); cur = []; }
      if (Math.abs(w[0]) > 60 * S || Math.abs(w[1]) > 60 * S || Math.abs(w[2]) > 60 * S) { if (cur.length > 1) runs.push(cur); cur = []; prev = null; continue; }
      cur.push(w); prev = w;
    }
    if (cur.length > 1) runs.push(cur);
    const grp = new T.Group(), PJ = this.settings.projector ? 1.5 : 1;
    const r = 0.036 * ((it.lw || 2.5) / 2.5) * PJ * (it.selected ? 1.35 : 1);
    const mat = new T.MeshPhongMaterial({ color: new T.Color(it.color || '#2d70b3'), shininess: 40, specular: 0x444444, clippingPlanes: this.clip });
    for (const run of runs) { const m = this._tubeFrom(run, r, mat); if (m) grp.add(m); }
    return grp;
  }
  _segments(it) {
    const grp = new T.Group(), PJ = this.settings.projector ? 1.5 : 1, r = 0.024 * ((it.lw || 2.5) / 2.5) * PJ * (it.selected ? 1.35 : 1);
    const mat = new T.MeshPhongMaterial({ color: new T.Color(it.color || '#2d70b3'), shininess: 40, specular: 0x444444, clippingPlanes: this.clip });
    for (const s of it.segs || []) {
      const a = s[0], b = s[1]; if (!a || !b || ![...a, ...b].every(fin)) continue;
      const m = this._tubeFrom([this.toWorld(...a), this.toWorld(...b)], r, mat); if (m) grp.add(m);
    }
    return grp;
  }
  _points(it) {
    const v = [];
    for (const p of it.pts || []) if (p && fin(p[0]) && fin(p[1]) && fin(p[2])) v.push(...this.toWorld(p[0], p[1], p[2]));
    if (!v.length) return null;
    const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(v, 3));
    const PJ = this.settings.projector ? 1.4 : 1, sz = (it.size || 11) * PJ * (it.selected ? 1.25 : 1) * (window.devicePixelRatio || 1) / (window.devicePixelRatio || 1);
    const m = new T.PointsMaterial({ color: new T.Color(it.color || '#000000'), size: sz, sizeAttenuation: false, map: this.dotTex, alphaTest: 0.5, transparent: false, clippingPlanes: this.clip, depthTest: true });
    const pts = new T.Points(g, m); pts.userData.pick = true; pts.renderOrder = 5;
    return pts;
  }
  _vectors(it) {
    const grp = new T.Group(), PJ = this.settings.projector ? 1.5 : 1;
    const r = 0.035 * ((it.lw || 2.5) / 2.5) * PJ * (it.selected ? 1.3 : 1);
    const mat = new T.MeshPhongMaterial({ color: new T.Color(it.color || '#2d70b3'), shininess: 40, specular: 0x444444, clippingPlanes: this.clip });
    const up = new T.Vector3(0, 1, 0);
    for (const vec of it.vecs || []) {
      const f = vec.from || [0, 0, 0], t = vec.to; if (!t || ![...f, ...t].every(fin)) continue;
      const a = new T.Vector3(...this.toWorld(...f)), b = new T.Vector3(...this.toWorld(...t)), d = b.clone().sub(a), L = d.length();
      if (L < 1e-9) continue;
      const head = Math.min(L * 0.35, 0.42 * PJ), hr = Math.min(head * 0.42, 0.17 * PJ), dir = d.clone().normalize();
      const shaft = new T.Mesh(new T.CylinderGeometry(r, r, Math.max(1e-6, L - head * 0.9), 10), mat);
      shaft.position.copy(a.clone().add(dir.clone().multiplyScalar((L - head * 0.9) / 2))); shaft.quaternion.setFromUnitVectors(up, dir); shaft.userData.pick = true;
      const cone = new T.Mesh(new T.ConeGeometry(hr, head, 18), mat);
      cone.position.copy(b.clone().sub(dir.clone().multiplyScalar(head / 2))); cone.quaternion.setFromUnitVectors(up, dir); cone.userData.pick = true;
      grp.add(shaft, cone);
    }
    return grp;
  }
  /* ---------- render ---------- */
  _render() {
    if (this.dirtyFrame) { this._buildFrame(); this.dirtyFrame = false; }
    if (this.dirtyItems) { this._buildItems(); this.dirtyItems = false; }
    const c = this.camera, d = this.dist;
    c.position.set(d * Math.cos(this.pitch) * Math.cos(this.yaw), d * Math.cos(this.pitch) * Math.sin(this.yaw), d * Math.sin(this.pitch));
    c.lookAt(0, 0, 0); c.updateMatrixWorld();
    this.rig.position.copy(c.position); this.rig.quaternion.copy(c.quaternion); this.rig.updateMatrixWorld(true);
    this.renderer.render(this.scene, c);
    this._placeLabels();
  }
}
root.Graph3D = Graph3D;
})(typeof window !== 'undefined' ? window : globalThis);
