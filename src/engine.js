/* Graphing calculator math engine: LaTeX lexer, parser, symbolic derivatives,
   list-aware evaluator, numeric integration, statistics, distributions, regression. */
(function (root) {
'use strict';

class PErr extends Error {}
class Pt { constructor(x, y, z) { this.x = x; this.y = y; if (z !== undefined) this.z = z; } }
class Cx { constructor(re, im) { this.re = re; this.im = im; } }
class Mat { constructor(rows) { this.rows = rows; this.r = rows.length; this.c = rows[0] ? rows[0].length : 0; } }
class Vec { constructor(from, to) { this.from = from; this.to = to; } }
class Xform { constructor(m) { this.m = m; } }
class Poly { constructor(pts) { this.pts = pts; } }
class Dist { constructor(kind, p) { this.kind = kind; this.p = p; } }
const isArr = Array.isArray;

const E = { ANG: 1, complex: true, mode: '2d', cas: null };
const G = Object.create(null);      // global variable values
const UF = Object.create(null);     // compiled user functions (incl. derivatives f', f'')
let DEFS = Object.create(null);     // user function definitions {params, body, dcache}
const S = { x: 0, y: 0, z: 0, t: 0, theta: 0, r: 0, u: 0, v: 0, rho: 0, phi: 0 };
const RESERVED = new Set(['x', 'y', 't', 'theta', 'r']);
const CONSTS = new Set(['pi', 'e', 'tau', 'infty']);
const GREEK = ['alpha','beta','gamma','delta','epsilon','varepsilon','zeta','eta','theta','vartheta','iota','kappa','lambda','mu','nu','xi','pi','rho','sigma','tau','upsilon','phi','varphi','chi','psi','omega','Gamma','Delta','Theta','Lambda','Xi','Pi','Sigma','Upsilon','Phi','Psi','Omega'];

/* ======================= numeric helpers ======================= */
function lgamma(z) {
  if (z < 0.5) return Math.log(Math.PI / Math.abs(Math.sin(Math.PI * z))) - lgamma(1 - z);
  z -= 1; const c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61503916999185, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  let x = c[0]; for (let i = 1; i < 9; i++) x += c[i] / (z + i); const t = z + 7.5;
  return 0.5 * Math.log(2 * Math.PI) + (z + 0.5) * Math.log(t) - t + Math.log(x);
}
function gamma(z) {
  if (Number.isInteger(z)) { if (z <= 0) return NaN; if (z > 171) return Infinity; let r = 1; for (let i = 2; i < z; i++) r *= i; return r; }
  if (z < 0.5) return Math.PI / (Math.sin(Math.PI * z) * gamma(1 - z));
  return Math.exp(lgamma(z));
}
function pw(a, b) {
  if (a < 0 && !Number.isInteger(b) && isFinite(b)) {
    for (let q = 3; q <= 99; q += 2) { const p = b * q, rp = Math.round(p); if (Math.abs(p - rp) < 1e-9) { const m = Math.pow(-a, b); return rp % 2 ? -m : m; } }
    return NaN;
  }
  return Math.pow(a, b);
}
function erf(x) { // Numerical Recipes erfc, ~1.2e-7
  const z = Math.abs(x), t = 1 / (1 + 0.5 * z);
  const r = t * Math.exp(-z * z - 1.26551223 + t * (1.00002368 + t * (0.37409196 + t * (0.09678418 + t * (-0.18628806 + t * (0.27886807 + t * (-1.13520398 + t * (1.48851587 + t * (-0.82215223 + t * 0.17087277)))))))));
  return x >= 0 ? 1 - r : r - 1;
}
function betacf(a, b, x) {
  let qab = a + b, qap = a + 1, qam = a - 1, c = 1, d = 1 - qab * x / qap;
  if (Math.abs(d) < 1e-300) d = 1e-300; d = 1 / d; let h = d;
  for (let m = 1; m <= 300; m++) {
    const m2 = 2 * m; let aa = m * (b - m) * x / ((qam + m2) * (a + m2));
    d = 1 + aa * d; if (Math.abs(d) < 1e-300) d = 1e-300; c = 1 + aa / c; if (Math.abs(c) < 1e-300) c = 1e-300; d = 1 / d; h *= d * c;
    aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2));
    d = 1 + aa * d; if (Math.abs(d) < 1e-300) d = 1e-300; c = 1 + aa / c; if (Math.abs(c) < 1e-300) c = 1e-300; d = 1 / d;
    const del = d * c; h *= del; if (Math.abs(del - 1) < 3e-14) break;
  }
  return h;
}
function ibeta(x, a, b) {
  if (x <= 0) return 0; if (x >= 1) return 1;
  const bt = Math.exp(lgamma(a + b) - lgamma(a) - lgamma(b) + a * Math.log(x) + b * Math.log(1 - x));
  return x < (a + 1) / (a + b + 2) ? bt * betacf(a, b, x) / a : 1 - bt * betacf(b, a, 1 - x) / b;
}
const gcd2 = (a, b) => { a = Math.abs(a); b = Math.abs(b); if (!Number.isInteger(a) || !Number.isInteger(b)) return NaN; while (b) [a, b] = [b, a % b]; return a; };
function mulberry(seed) { let a = seed >>> 0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

/* ======================= value helpers ======================= */
const flat = a => isArr(a) ? a.flat(Infinity) : [a];
const nums = a => flat(a).filter(v => typeof v === 'number');
function bc1(f, a) { if (isArr(a)) return a.map(v => bc1(f, v)); return typeof a === 'number' ? f(a) : NaN; }
function bc2(f, a, b) {
  if (f === MUL && isM(a) && isArr(b) && b.length === a.c && b.every(sc)) return matVec(a, b);
  const aa = isArr(a), bb = isArr(b);
  if (aa !== bb && NUMOP) { // list ∘ number: fast loop for plain arithmetic
    const nf = NUMOP.get(f);
    if (nf) {
      if (aa && typeof b === 'number') { const n = a.length, r = new Array(n); for (let i = 0; i < n; i++) { const x = a[i]; r[i] = typeof x === 'number' ? nf(x, b) : bc2(f, x, b); } return r; }
      if (bb && typeof a === 'number') { const n = b.length, r = new Array(n); for (let i = 0; i < n; i++) { const y = b[i]; r[i] = typeof y === 'number' ? nf(a, y) : bc2(f, a, y); } return r; }
    }
  }
  if (aa || bb) {
    if (!aa) return b.map(v => bc2(f, a, v));
    if (!bb) return a.map(v => bc2(f, v, b));
    const n = Math.min(a.length, b.length), r = new Array(n);
    for (let i = 0; i < n; i++) r[i] = bc2(f, a[i], b[i]);
    return r;
  }
  return f(a, b);
}
function bcN(f, args) {
  let n = -1;
  for (const a of args) if (isArr(a)) n = n < 0 ? a.length : Math.min(n, a.length);
  if (n < 0) return f(...args);
  const r = new Array(n);
  for (let i = 0; i < n; i++) r[i] = bcN(f, args.map(a => isArr(a) ? a[i] : a));
  return r;
}
const num = v => typeof v === 'number';
const isC = v => v instanceof Cx;
const sc = v => num(v) || isC(v);                       // scalar (real or complex)
const C = (re, im) => (im === 0 || Math.abs(im) <= 1e-14 * Math.max(1, Math.abs(re))) ? re : new Cx(re, im);
const toC = v => isC(v) ? v : new Cx(v, 0);
const cadd = (a, b) => { a = toC(a); b = toC(b); return C(a.re + b.re, a.im + b.im); };
const csub = (a, b) => { a = toC(a); b = toC(b); return C(a.re - b.re, a.im - b.im); };
const cmul = (a, b) => { a = toC(a); b = toC(b); return C(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re); };
const cdiv = (a, b) => { a = toC(a); b = toC(b); const d = b.re * b.re + b.im * b.im; return C((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d); };
const cabs = a => isC(a) ? Math.hypot(a.re, a.im) : Math.abs(a);
const carg = a => isC(a) ? Math.atan2(a.im, a.re) : (a < 0 ? Math.PI : 0);
const cexp = a => { a = toC(a); const m = Math.exp(a.re); return C(m * Math.cos(a.im), m * Math.sin(a.im)); };
const cln = a => { if (num(a) && a > 0) return Math.log(a); return C(Math.log(cabs(a)), carg(a)); };
const cpow = (a, b) => {
  if (num(a) && num(b)) { const r = pw(a, b); if (!Number.isNaN(r) || !E.complex) return r; }
  if ((num(a) && a === 0) || (isC(a) && a.re === 0 && a.im === 0)) return (num(b) ? b : b.re) > 0 ? 0 : NaN;
  if (num(b) && Number.isInteger(b) && Math.abs(b) <= 64) { let r = 1, base = b < 0 ? cdiv(1, a) : a; for (let k = 0; k < Math.abs(b); k++) r = cmul(r, base); return r; }
  return cexp(cmul(b, cln(a)));
};
const csqrt = a => { if (num(a)) return a >= 0 ? Math.sqrt(a) : (E.complex ? C(0, Math.sqrt(-a)) : NaN); const m = cabs(a); return C(Math.sqrt((m + a.re) / 2), Math.sign(a.im || 1) * Math.sqrt((m - a.re) / 2)); };
const csin = a => { a = toC(a); return C(Math.sin(a.re) * Math.cosh(a.im), Math.cos(a.re) * Math.sinh(a.im)); };
const ccos = a => { a = toC(a); return C(Math.cos(a.re) * Math.cosh(a.im), -Math.sin(a.re) * Math.sinh(a.im)); };
const I = new Cx(0, 1);
// complex versions of scalar functions (used when the argument is complex, or a real argument falls outside the real domain)
const CF = {
  sqrt: csqrt, exp: cexp, ln: cln, log: a => cdiv(cln(a), Math.LN10), abs: cabs,
  sin: a => csin(cmul(a, E.ANG)), cos: a => ccos(cmul(a, E.ANG)), tan: a => cdiv(csin(cmul(a, E.ANG)), ccos(cmul(a, E.ANG))),
  sinh: a => cmul(-1, cmul(I, csin(cmul(I, a)))), cosh: a => ccos(cmul(I, a)), tanh: a => cdiv(cmul(-1, cmul(I, csin(cmul(I, a)))), ccos(cmul(I, a))),
  arcsin: a => cdiv(cmul(cmul(-1, I), cln(cadd(cmul(I, a), csqrt(csub(1, cmul(a, a)))))), E.ANG),
  arccos: a => cdiv(csub(Math.PI / 2, cmul(cmul(-1, I), cln(cadd(cmul(I, a), csqrt(csub(1, cmul(a, a))))))), E.ANG),
  arctan: a => cdiv(cmul(new Cx(0, 0.5), csub(cln(csub(1, cmul(I, a))), cln(cadd(1, cmul(I, a))))), E.ANG),
  arccosh: a => cln(cadd(a, cmul(csqrt(cadd(a, 1)), csqrt(csub(a, 1))))), arctanh: a => cmul(0.5, csub(cln(cadd(1, a)), cln(csub(1, a)))),
  arcsinh: a => cln(cadd(a, csqrt(cadd(cmul(a, a), 1)))),
  cbrt: a => cpow(a, 1 / 3), nthroot: (a, n) => cpow(a, cdiv(1, n)), logbase: (a, b) => cdiv(cln(a), cln(b)),
  sec: a => cdiv(1, ccos(cmul(a, E.ANG))), csc: a => cdiv(1, csin(cmul(a, E.ANG))), cot: a => cdiv(ccos(cmul(a, E.ANG)), csin(cmul(a, E.ANG))),
  real: a => isC(a) ? a.re : a, imag: a => isC(a) ? a.im : 0, conj: a => isC(a) ? C(a.re, -a.im) : a, arg: carg, sign: a => isC(a) ? cdiv(a, cabs(a)) : Math.sign(a),
};
// complex Γ (Lanczos, g = 7) and Riemann ζ (Euler–Maclaurin, with the reflection formula for Re s < ½)
const LZ = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
function cgamma(z) {
  z = toC(z);
  if (z.re < 0.5) return cdiv(Math.PI, cmul(csin(cmul(Math.PI, z)), cgamma(csub(1, z))));
  const w = csub(z, 1); let x = LZ[0]; for (let i = 1; i < 9; i++) x = cadd(x, cdiv(LZ[i], cadd(w, i)));
  const t = cadd(w, 7.5);
  return cmul(cmul(Math.sqrt(2 * Math.PI), cmul(cpow(t, cadd(w, 0.5)), cexp(cmul(-1, t)))), x);
}
const BERN = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330, 854513 / 138, -236364091 / 2730];
function czeta(z) {
  z = toC(z); const sr = z.re, si = z.im;
  if (Math.abs(sr - 1) < 1e-12 && Math.abs(si) < 1e-12) return NaN; // pole
  if (sr < -1) { // ζ(s) = 2^s π^{s−1} sin(πs/2) Γ(1−s) ζ(1−s)
    if (si === 0 && sr < 0 && Number.isInteger(sr / 2)) return 0; // trivial zeros
    const one = csub(1, z);
    return cmul(cmul(cmul(cpow(2, z), cpow(Math.PI, csub(z, 1))), csin(cmul(Math.PI / 2, z))), cmul(cgamma(one), czeta(one)));
  }
  const N = Math.min(400, 12 + Math.ceil(Math.hypot(sr, si) / 2));
  let re = 0, im = 0;
  const npow = (n, ar, ai) => { const l = Math.log(n), m = Math.exp(ar * l); return [m * Math.cos(ai * l), m * Math.sin(ai * l)]; }; // n^(ar + i ai)
  for (let n = 1; n < N; n++) { const [a, b] = npow(n, -sr, -si); re += a; im += b; }
  const [p0r, p0i] = npow(N, -sr, -si); // N^{-s}
  const q = cdiv(cmul(new Cx(p0r, p0i), N), csub(z, 1)); // N^{1−s}/(s−1)
  let acc = C(re + p0r / 2 + toC(q).re, im + p0i / 2 + toC(q).im);
  let rising = toC(z), fact = 2, Npow = cdiv(new Cx(p0r, p0i), N); // s, (2k)!, N^{-s-1}
  for (let k = 1; k <= BERN.length; k++) {
    const term = cmul(cmul(BERN[k - 1] / fact, rising), Npow);
    acc = cadd(acc, term);
    if (cabs(term) < 1e-16 * cabs(acc)) break;
    rising = cmul(cmul(rising, cadd(z, 2 * k - 1)), cadd(z, 2 * k)); fact *= (2 * k + 1) * (2 * k + 2); Npow = cdiv(Npow, N * N);
  }
  return acc;
}
CF.zeta = czeta; CF.factorial = a => cgamma(cadd(a, 1)); CF.Gamma = cgamma;
CF.sgn = CF.sign; CF.arsinh = CF.arcsinh; CF.arcosh = CF.arccosh; CF.artanh = CF.arctanh;
// matrices
const isM = v => v instanceof Mat;
const mmap = (A, f) => new Mat(A.rows.map(r => r.map(f)));
function mmul(A, B) {
  if (A.c !== B.r) return NaN;
  const out = [];
  for (let i = 0; i < A.r; i++) { const row = []; for (let j = 0; j < B.c; j++) { let s = 0; for (let k = 0; k < A.c; k++) s = cadd(s, cmul(A.rows[i][k], B.rows[k][j])); row.push(s); } out.push(row); }
  return new Mat(out);
}
const ptArr = p => p.z !== undefined ? [p.x, p.y, p.z] : [p.x, p.y];
const arrPt = a => a.length === 3 ? new Pt(a[0], a[1], a[2]) : new Pt(a[0], a[1]);
function matVec(A, v) { // v: Pt or list
  const arr = v instanceof Pt ? ptArr(v) : v; if (arr.length !== A.c) return NaN;
  const out = A.rows.map(r => r.reduce((s, x, k) => cadd(s, cmul(x, arr[k])), 0));
  return v instanceof Pt ? arrPt(out) : out;
}
const ptop = (f, a, b) => b.z !== undefined || a.z !== undefined ? new Pt(f(a.x, b.x), f(a.y, b.y), f(a.z || 0, b.z || 0)) : new Pt(f(a.x, b.x), f(a.y, b.y));
// vectors (arrows): + and − add displacements tip-to-tail, scalars stretch, matrices transform both ends
const vd = v => SUB(v.to, v.from);
const vecArith = (op, a, b) => {
  if (a instanceof Vec && b instanceof Vec) return new Vec(a.from, op === '+' ? ADD(a.to, vd(b)) : SUB(a.to, vd(b)));
  if (a instanceof Vec && b instanceof Pt) return new Vec(a.from, op === '+' ? ADD(a.to, b) : SUB(a.to, b));
  return NaN;
};
const ADD0 = (a, b) => num(a) && num(b) ? a + b : (sc(a) && sc(b)) ? cadd(a, b) : (a instanceof Pt && b instanceof Pt) ? ptop((x, y) => x + y, a, b) : (isM(a) && isM(b) && a.r === b.r && a.c === b.c) ? new Mat(a.rows.map((r, i) => r.map((x, j) => cadd(x, b.rows[i][j])))) : NaN;
const SUB0 = (a, b) => num(a) && num(b) ? a - b : (sc(a) && sc(b)) ? csub(a, b) : (a instanceof Pt && b instanceof Pt) ? ptop((x, y) => x - y, a, b) : (isM(a) && isM(b) && a.r === b.r && a.c === b.c) ? new Mat(a.rows.map((r, i) => r.map((x, j) => csub(x, b.rows[i][j])))) : NaN;
function ADD(a, b) { return (a instanceof Vec || b instanceof Vec) ? (a instanceof Vec ? vecArith('+', a, b) : vecArith('+', b, a)) : ADD0(a, b); }
function SUB(a, b) { return a instanceof Vec ? vecArith('-', a, b) : SUB0(a, b); }
const MUL = (a, b) => {
  if (num(a) && num(b)) return a * b;
  if (sc(a) && sc(b)) return cmul(a, b);
  if (num(a) && b instanceof Pt) return ptop((x, y) => a * y, b, b);
  if (a instanceof Pt && num(b)) return ptop((x) => x * b, a, a);
  if (isM(a) && isM(b)) return mmul(a, b);
  if (isM(a) && sc(b)) return mmap(a, x => cmul(x, b));
  if (sc(a) && isM(b)) return mmap(b, x => cmul(a, x));
  if (isM(a) && b instanceof Pt) return matVec(a, b);
  if (isM(a) && b instanceof Vec) { const f = matVec(a, b.from), t = matVec(a, b.to); return f instanceof Pt && t instanceof Pt ? new Vec(f, t) : NaN; }
  if (a instanceof Vec && b instanceof Vec) { const u = ptArr(vd(a)), v = ptArr(vd(b)); return u.length === v.length ? u.reduce((t, x, i) => t + x * v[i], 0) : NaN; } // a·b
  if (num(a) && b instanceof Vec) return new Vec(b.from, ADD0(b.from, MUL(a, vd(b))));
  if (a instanceof Vec && num(b)) return new Vec(a.from, ADD0(a.from, MUL(b, vd(a))));
  if (a instanceof Pt && b instanceof Pt) { const u = ptArr(a), v = ptArr(b); return u.length === v.length ? u.reduce((t, x, i) => t + x * v[i], 0) : NaN; } // (a,b)·(c,d) is the dot product
  return NaN;
};
let NUMOP = null;
const DIV = (a, b) => (a instanceof Vec && num(b)) ? MUL(a, 1 / b) : num(a) && num(b) ? a / b : (sc(a) && sc(b)) ? cdiv(a, b) : (a instanceof Pt && num(b)) ? ptop(x => x / b, a, a) : (isM(a) && sc(b)) ? mmap(a, x => cdiv(x, b)) : NaN;
NUMOP = new Map([[ADD, (x, y) => x + y], [SUB, (x, y) => x - y], [MUL, (x, y) => x * y], [DIV, (x, y) => x / y]]);
const POW = (a, b) => {
  if (num(a) && num(b)) { const r = pw(a, b); return (Number.isNaN(r) && E.complex && isFinite(a) && isFinite(b)) ? cpow(a, b) : r; }
  if (sc(a) && sc(b)) return cpow(a, b);
  if (isM(a) && num(b) && Number.isInteger(b)) { if (a.r !== a.c) return NaN; let base = b < 0 ? minv(a) : a, r = identity(a.r); if (!isM(base)) return NaN; for (let k = 0; k < Math.abs(b); k++) r = mmul(r, base); return r; }
  return NaN;
};
const NEG = a => a instanceof Vec ? new Vec(a.from, SUB0(a.from, vd(a))) : num(a) ? -a : isC(a) ? C(-a.re, -a.im) : a instanceof Pt ? ptop(x => -x, a, a) : isM(a) ? mmap(a, x => cmul(-1, x)) : NaN;
const identity = n => new Mat([...Array(n)].map((_, i) => [...Array(n)].map((_, j) => i === j ? 1 : 0)));
function rref(A) {
  const M = A.rows.map(r => r.map(v => num(v) ? v : NaN)), R = A.r, Cc = A.c; let lead = 0;
  for (let r = 0; r < R && lead < Cc; r++) {
    let i = r; while (Math.abs(M[i][lead]) < 1e-12) { i++; if (i === R) { i = r; lead++; if (lead === Cc) return new Mat(M.map(row => row.map(v => Math.abs(v) < 1e-12 ? 0 : v))); } }
    [M[i], M[r]] = [M[r], M[i]]; const lv = M[r][lead]; M[r] = M[r].map(v => v / lv);
    for (let k = 0; k < R; k++) if (k !== r) { const f = M[k][lead]; M[k] = M[k].map((v, j) => v - f * M[r][j]); }
    lead++;
  }
  return new Mat(M.map(row => row.map(v => Math.abs(v) < 1e-12 ? 0 : v)));
}
function mdet(A) {
  if (!isM(A) || A.r !== A.c) return NaN;
  const n = A.r, M = A.rows.map(r => r.slice()); let d = 1;
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (cabs(M[r][c]) > cabs(M[p][c])) p = r;
    if (cabs(M[p][c]) < 1e-14) return 0;
    if (p !== c) { [M[p], M[c]] = [M[c], M[p]]; d = cmul(d, -1); }
    d = cmul(d, M[c][c]);
    for (let r = c + 1; r < n; r++) { const f = cdiv(M[r][c], M[c][c]); for (let k = c; k < n; k++) M[r][k] = csub(M[r][k], cmul(f, M[c][k])); }
  }
  return d;
}
function minv(A) {
  if (!isM(A) || A.r !== A.c) return NaN; const n = A.r;
  const aug = new Mat(A.rows.map((r, i) => [...r, ...identity(n).rows[i]]));
  if (Math.abs(mdet(A)) < 1e-14) return NaN;
  const R = rref(aug); return new Mat(R.rows.map(r => r.slice(n)));
}
function eigen(A) { // eigenvalues via characteristic polynomial roots (Durand–Kerner)
  if (!isM(A) || A.r !== A.c) return NaN; const n = A.r;
  // Faddeev–LeVerrier for characteristic polynomial coefficients
  let Mk = identity(n), c = [1];
  for (let k = 1; k <= n; k++) {
    const AM = mmul(A, Mk); let tr = 0; for (let i = 0; i < n; i++) tr = cadd(tr, AM.rows[i][i]);
    const ck = cdiv(cmul(-1, tr), k); c.push(ck);
    Mk = new Mat(AM.rows.map((r, i) => r.map((v, j) => cadd(v, i === j ? ck : 0))));
  }
  let roots = [...Array(n)].map((_, k) => cpow(new Cx(0.4, 0.9), k));
  const P = z => c.reduce((s, ck) => cadd(cmul(s, z), ck), 0);
  for (let it = 0; it < 500; it++) {
    let ch = 0;
    roots = roots.map((z, i) => { let den = 1; roots.forEach((w, j) => { if (j !== i) den = cmul(den, csub(z, w)); }); const nz = csub(z, cdiv(P(z), den)); ch = Math.max(ch, cabs(csub(nz, z))); return nz; });
    if (ch < 1e-14) break;
  }
  return roots.map(z => { const zc = toC(z); return C(Math.abs(zc.re) < 1e-11 ? 0 : +zc.re.toPrecision(13), Math.abs(zc.im) < 1e-9 ? 0 : +zc.im.toPrecision(13)); }).sort((a, b) => (num(b) ? b : b.re) - (num(a) ? a : a.re));
}
const vecArr = v => v instanceof Vec ? ptArr(vd(v)) : v instanceof Pt ? ptArr(v) : isArr(v) ? v : isM(v) && (v.c === 1 || v.r === 1) ? v.rows.flat() : null;
function cmpOp(op, a, b) {
  if (!num(a) || !num(b)) return false;
  switch (op) { case '<': return a < b; case '>': return a > b; case '<=': return a <= b; case '>=': return a >= b; default: return Math.abs(a - b) <= 1e-12 * Math.max(1, Math.abs(a)); }
}

/* ======================= statistics ======================= */
const total = a => nums(a).reduce((s, v) => s + v, 0);
const mean = a => { const n = nums(a); return n.length ? total(n) / n.length : NaN; };
const sorted = a => nums(a).slice().sort((x, y) => x - y);
function median(a) { const s = sorted(a), n = s.length; if (!n) return NaN; return n % 2 ? s[(n - 1) / 2] : (s[n / 2 - 1] + s[n / 2]) / 2; }
function quantile(a, p) { const s = sorted(a), n = s.length; if (!n || !(p >= 0 && p <= 1)) return NaN; const h = (n - 1) * p, lo = Math.floor(h); return s[lo] + (h - lo) * ((s[Math.min(lo + 1, n - 1)]) - s[lo]); }
function quartile(a, q) {
  const s = sorted(a), n = s.length; q = Math.round(q); if (!n || q < 0 || q > 4) return NaN;
  if (q === 0) return s[0]; if (q === 4) return s[n - 1]; if (q === 2) return median(s);
  const half = Math.floor(n / 2); return q === 1 ? median(s.slice(0, half)) : median(s.slice(n - half));
}
function variance(a, pop) { const n = nums(a), m = mean(n); if (n.length < (pop ? 1 : 2)) return NaN; return n.reduce((s, v) => s + (v - m) ** 2, 0) / (n.length - (pop ? 0 : 1)); }
function cov(a, b, pop) { const x = nums(a), y = nums(b), n = Math.min(x.length, y.length); if (n < 2) return NaN; const mx = mean(x.slice(0, n)), my = mean(y.slice(0, n)); let s = 0; for (let i = 0; i < n; i++) s += (x[i] - mx) * (y[i] - my); return s / (n - (pop ? 0 : 1)); }
function corr(a, b) { const x = nums(a), y = nums(b), n = Math.min(x.length, y.length); return cov(x.slice(0, n), y.slice(0, n), true) / Math.sqrt(variance(x.slice(0, n), true) * variance(y.slice(0, n), true)); }
function ranks(a) { const s = a.map((v, i) => [v, i]).sort((p, q) => p[0] - q[0]), r = new Array(a.length); for (let i = 0; i < s.length;) { let j = i; while (j + 1 < s.length && s[j + 1][0] === s[i][0]) j++; for (let k = i; k <= j; k++) r[s[k][1]] = (i + j) / 2 + 1; i = j + 1; } return r; }

/* ======================= distributions ======================= */
function distPdf(d, x) {
  const p = d.p;
  switch (d.kind) {
    case 'normal': return Math.exp(-0.5 * ((x - p[0]) / p[1]) ** 2) / (p[1] * Math.sqrt(2 * Math.PI));
    case 'uniform': return x >= p[0] && x <= p[1] ? 1 / (p[1] - p[0]) : 0;
    case 't': { const v = p[0]; return Math.exp(lgamma((v + 1) / 2) - lgamma(v / 2)) / Math.sqrt(v * Math.PI) * Math.pow(1 + x * x / v, -(v + 1) / 2); }
    case 'binomial': { const n = p[0], q = p[1]; if (!Number.isInteger(x) || x < 0 || x > n) return 0; return Math.exp(lgamma(n + 1) - lgamma(x + 1) - lgamma(n - x + 1) + x * Math.log(q) + (n - x) * Math.log(1 - q)); }
    case 'poisson': { const l = p[0]; if (!Number.isInteger(x) || x < 0) return 0; return Math.exp(-l + x * Math.log(l) - lgamma(x + 1)); }
  }
  return NaN;
}
function distCdf(d, x) {
  const p = d.p;
  switch (d.kind) {
    case 'normal': return 0.5 * (1 + erf((x - p[0]) / (p[1] * Math.SQRT2)));
    case 'uniform': return x <= p[0] ? 0 : x >= p[1] ? 1 : (x - p[0]) / (p[1] - p[0]);
    case 't': { const v = p[0], ib = ibeta(v / (v + x * x), v / 2, 0.5); return x >= 0 ? 1 - 0.5 * ib : 0.5 * ib; }
    case 'binomial': case 'poisson': { if (x < 0) return 0; let s = 0; const k = Math.floor(x); for (let i = 0; i <= k && i <= 1e5; i++) s += distPdf(d, i); return Math.min(1, s); }
  }
  return NaN;
}
function distMethod(d, m, args) {
  if (!(d instanceof Dist)) return NaN;
  if (m === 'pdf') return bc1(x => distPdf(d, x), args[0]);
  if (m === 'cdf') return args.length > 1 ? bc2((a, b) => distCdf(d, b) - distCdf(d, a - (d.kind === 'binomial' || d.kind === 'poisson' ? 1 : 0)), args[0], args[1]) : bc1(x => distCdf(d, x), args[0]);
  if (m === 'mean') { const p = d.p; return { normal: p[0], uniform: (p[0] + p[1]) / 2, t: 0, binomial: p[0] * p[1], poisson: p[0] }[d.kind]; }
  if (m === 'stdev') { const p = d.p; return { normal: p[1], uniform: (p[1] - p[0]) / Math.sqrt(12), t: p[0] > 2 ? Math.sqrt(p[0] / (p[0] - 2)) : NaN, binomial: Math.sqrt(p[0] * p[1] * (1 - p[1])), poisson: Math.sqrt(p[0]) }[d.kind]; }
  throw new PErr(`Distributions have no '${m}' method`);
}

/* ======================= function library ======================= */
// kind: s = scalar (broadcast), l = takes raw values (lists, points)
const FN = Object.create(null);
const def = (names, ar, kind, f) => names.split(' ').forEach(n => FN[n] = { ar, kind, f });
const A = () => E.ANG;
def('sin', [1, 1], 's', v => Math.sin(v * A())); def('cos', [1, 1], 's', v => Math.cos(v * A())); def('tan', [1, 1], 's', v => Math.tan(v * A()));
def('sec', [1, 1], 's', v => 1 / Math.cos(v * A())); def('csc', [1, 1], 's', v => 1 / Math.sin(v * A())); def('cot', [1, 1], 's', v => 1 / Math.tan(v * A()));
def('arcsin', [1, 1], 's', v => Math.asin(v) / A()); def('arccos', [1, 1], 's', v => Math.acos(v) / A());
def('arctan', [1, 2], 's', (v, w) => (w === undefined ? Math.atan(v) : Math.atan2(v, w)) / A());
def('arcsec', [1, 1], 's', v => Math.acos(1 / v) / A()); def('arccsc', [1, 1], 's', v => Math.asin(1 / v) / A()); def('arccot', [1, 1], 's', v => (v === 0 ? Math.PI / 2 : Math.atan(1 / v) + (v < 0 ? Math.PI : 0)) / A());
def('sinh', [1, 1], 's', Math.sinh); def('cosh', [1, 1], 's', Math.cosh); def('tanh', [1, 1], 's', Math.tanh);
def('sech', [1, 1], 's', v => 1 / Math.cosh(v)); def('csch', [1, 1], 's', v => 1 / Math.sinh(v)); def('coth', [1, 1], 's', v => 1 / Math.tanh(v));
def('arcsinh arsinh', [1, 1], 's', Math.asinh); def('arccosh arcosh', [1, 1], 's', Math.acosh); def('arctanh artanh', [1, 1], 's', Math.atanh);
def('arcsech arsech', [1, 1], 's', v => Math.acosh(1 / v)); def('arccsch arcsch', [1, 1], 's', v => Math.asinh(1 / v)); def('arccoth arcoth', [1, 1], 's', v => Math.atanh(1 / v));
def('sqrt', [1, 1], 's', Math.sqrt); def('cbrt', [1, 1], 's', Math.cbrt);
def('nthroot', [2, 2], 's', (x, n) => pw(x, 1 / n));
def('ln', [1, 1], 's', Math.log); def('exp', [1, 1], 's', Math.exp);
def('log', [1, 1], 's', Math.log10);
def('logbase', [2, 2], 's', (x, b) => Math.log(x) / Math.log(b));
def('abs', [1, 1], 's', Math.abs); def('sign sgn signum', [1, 1], 's', Math.sign);
def('floor', [1, 1], 's', Math.floor); def('ceil', [1, 1], 's', Math.ceil);
def('round', [1, 2], 's', (x, n) => { if (n === undefined) return Math.round(x); const k = Math.pow(10, Math.round(n)); return Math.round(x * k) / k; });
def('mod', [2, 2], 's', (a, b) => ((a % b) + b) % b);
def('nCr', [2, 2], 's', (n, k) => (Number.isInteger(n) && Number.isInteger(k)) ? (k < 0 || k > n ? 0 : Math.round(gamma(n + 1) / (gamma(k + 1) * gamma(n - k + 1)))) : gamma(n + 1) / (gamma(k + 1) * gamma(n - k + 1)));
def('nPr', [2, 2], 's', (n, k) => gamma(n + 1) / gamma(n - k + 1));
def('factorial', [1, 1], 's', v => gamma(v + 1));
def('erf', [1, 1], 's', erf);
def('gamma', [1, 1], 's', gamma);
def('min', [1, Infinity], 'l', (...a) => { const n = nums(a); return n.length ? Math.min(...n) : NaN; });
def('max', [1, Infinity], 'l', (...a) => { const n = nums(a); return n.length ? Math.max(...n) : NaN; });
def('gcd', [1, Infinity], 'l', (...a) => { const n = nums(a); return n.length ? n.reduce(gcd2) : NaN; });
def('lcm', [1, Infinity], 'l', (...a) => { const n = nums(a); return n.length ? n.reduce((x, y) => { const g = gcd2(x, y); return g ? Math.abs(x * y) / g : 0; }) : NaN; });
def('total', [1, Infinity], 'l', (...a) => total(a)); def('mean', [1, Infinity], 'l', (...a) => mean(a));
def('median', [1, Infinity], 'l', (...a) => median(a)); def('length', [1, 1], 'l', a => isArr(a) ? a.length : 1);
def('count', [1, 1], 'l', a => isArr(a) ? a.length : 1);
def('quartile', [2, 2], 'l', (a, q) => bc1(qq => quartile(a, qq), q)); def('quantile', [2, 2], 'l', (a, p) => bc1(pp => quantile(a, pp), p));
def('stdev stddev', [1, Infinity], 'l', (...a) => Math.sqrt(variance(a))); def('stdevp stddevp', [1, Infinity], 'l', (...a) => Math.sqrt(variance(a, true)));
def('var variance', [1, Infinity], 'l', (...a) => variance(a)); def('varp', [1, Infinity], 'l', (...a) => variance(a, true));
def('mad', [1, Infinity], 'l', (...a) => { const n = nums(a), m = mean(n); return mean(n.map(v => Math.abs(v - m))); });
def('cov', [2, 2], 'l', (a, b) => cov(a, b)); def('covp', [2, 2], 'l', (a, b) => cov(a, b, true));
def('corr', [2, 2], 'l', corr);
def('spearman', [2, 2], 'l', (a, b) => { const x = nums(a), y = nums(b), n = Math.min(x.length, y.length); return corr(ranks(x.slice(0, n)), ranks(y.slice(0, n))); });
def('sort', [1, 2], 'l', (a, k) => { if (!isArr(a)) return [a]; if (k === undefined) return a.slice().sort((p, q) => (num(p) && num(q)) ? p - q : 0); const idx = a.map((_, i) => i).sort((i, j) => k[i] - k[j]); return idx.map(i => a[i]); });
def('shuffle', [1, 2], 'l', (a, seed) => { if (!isArr(a)) return [a]; const r = mulberry(seed === undefined ? 7 : seed * 7919), b = a.slice(); for (let i = b.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [b[i], b[j]] = [b[j], b[i]]; } return b; });
def('unique', [1, 1], 'l', a => { if (!isArr(a)) return [a]; const out = []; for (const v of a) if (!out.some(w => w === v || (w instanceof Pt && v instanceof Pt && w.x === v.x && w.y === v.y))) out.push(v); return out; });
def('join', [1, Infinity], 'l', (...a) => a.flatMap(v => isArr(v) ? v : [v]));
def('random', [0, 3], 'l', (a, b, c) => {
  if (a === undefined) return mulberry(1)();
  if (isArr(a)) { const n = b === undefined ? 1 : b, r = mulberry((c === undefined ? 1 : c) * 104729 + 3); const out = []; for (let i = 0; i < n; i++) out.push(a[Math.floor(r() * a.length)]); return b === undefined ? out[0] : out; }
  if (a instanceof Dist) { const n = b === undefined ? 1 : b, r = mulberry(17); const out = []; for (let i = 0; i < n; i++) { const u = r(); let lo = -1e3, hi = 1e3; for (let k = 0; k < 80; k++) { const m = (lo + hi) / 2; if (distCdf(a, m) < u) lo = m; else hi = m; } out.push((lo + hi) / 2); } return b === undefined ? out[0] : out; }
  const r = mulberry((b === undefined ? 1 : b) * 7919 + 1); const out = []; for (let i = 0; i < a; i++) out.push(r()); return out;
});
def('distance', [2, 2], 'l', (p, q) => bc2((p, q) => (p instanceof Pt && q instanceof Pt) ? Math.hypot(p.x - q.x, p.y - q.y) : NaN, p, q));
def('midpoint', [2, 2], 'l', (p, q) => bc2((p, q) => (p instanceof Pt && q instanceof Pt) ? new Pt((p.x + q.x) / 2, (p.y + q.y) / 2) : NaN, p, q));
def('polygon', [1, Infinity], 'l', (...a) => {
  if (a.length === 2 && isArr(a[0]) && isArr(a[1]) && num(a[0][0])) return new Poly(a[0].map((x, i) => new Pt(x, a[1][i])));
  return new Poly(a.flatMap(v => isArr(v) ? v : [v]).filter(p => p instanceof Pt));
});
def('normaldist', [0, 2], 'l', (m = 0, s = 1) => new Dist('normal', [m, s]));
def('tdist', [1, 1], 'l', v => new Dist('t', [v]));
def('uniformdist', [0, 2], 'l', (a = 0, b = 1) => new Dist('uniform', [a, b]));
def('binomialdist', [1, 2], 'l', (n, p = 0.5) => new Dist('binomial', [n, p]));
def('poissondist', [1, 1], 'l', l => new Dist('poisson', [l]));
def('real', [1, 1], 's', a => a); def('imag', [1, 1], 's', () => 0); def('conj', [1, 1], 's', a => a); def('arg', [1, 1], 's', a => a < 0 ? Math.PI : a === 0 ? 0 : 0);
def('det', [1, 1], 'l', A => mdet(A)); def('inv inverse', [1, 1], 'l', A => isM(A) ? minv(A) : sc(A) ? cdiv(1, A) : NaN);
def('transpose', [1, 1], 'l', A => isM(A) ? new Mat(A.rows[0].map((_, j) => A.rows.map(r => r[j]))) : NaN);
def('rref', [1, 1], 'l', A => isM(A) ? rref(A) : NaN);
def('trace', [1, 1], 'l', A => { if (!isM(A) || A.r !== A.c) return NaN; let t = 0; for (let i = 0; i < A.r; i++) t = cadd(t, A.rows[i][i]); return t; });
def('rank', [1, 1], 'l', A => isM(A) ? rref(A).rows.filter(r => r.some(v => Math.abs(v) > 1e-10)).length : NaN);
def('eigenvalues eig', [1, 1], 'l', eigen);
def('identity', [1, 1], 'l', n => num(n) && n >= 1 && n <= 20 ? identity(Math.round(n)) : NaN);
def('dot', [2, 2], 'l', (a, b) => { const u = vecArr(a), v = vecArr(b); if (!u || !v || u.length !== v.length) return NaN; return u.reduce((s, x, i) => cadd(s, cmul(x, v[i])), 0); });
def('cross', [2, 2], 'l', (a, b) => { const u = vecArr(a), v = vecArr(b); if (!u || !v) return NaN; const [a1, a2, a3 = 0] = u, [b1, b2, b3 = 0] = v; const c = new Pt(a2 * b3 - a3 * b2, a3 * b1 - a1 * b3, a1 * b2 - a2 * b1); return (a instanceof Vec && b instanceof Vec) ? new Vec(new Pt(0, 0, 0), c) : c; });
def('norm magnitude', [1, 1], 'l', a => { const u = vecArr(a); if (u) return Math.sqrt(u.reduce((s, x) => s + cabs(x) ** 2, 0)); if (isM(a)) return Math.sqrt(a.rows.flat().reduce((s, x) => s + cabs(x) ** 2, 0)); return cabs(a); });
def('unit normalize', [1, 1], 'l', a => { const u = vecArr(a); if (!u) return NaN; const m = Math.hypot(...u); return arrPt(u.map(x => x / m)); });
def('proj', [2, 2], 'l', (a, b) => { const u = vecArr(a), v = vecArr(b); if (!u || !v) return NaN; const k = u.reduce((s, x, i) => s + x * v[i], 0) / v.reduce((s, x) => s + x * x, 0); return arrPt(v.map(x => x * k)); });
def('angle', [2, 2], 'l', (a, b) => { const u = vecArr(a), v = vecArr(b); if (!u || !v) return NaN; const d = u.reduce((s, x, i) => s + x * v[i], 0); return Math.acos(Math.max(-1, Math.min(1, d / (Math.hypot(...u) * Math.hypot(...v))))) / E.ANG; });
def('vector', [1, 2], 'l', (a, b) => { const P = v => isArr(v) && (v.length === 2 || v.length === 3) && v.every(num) ? arrPt(v) : v; a = P(a); b = P(b); if (b === undefined) { b = a; a = a instanceof Pt && a.z !== undefined ? new Pt(0, 0, 0) : new Pt(0, 0); } return bc2((p, q) => (p instanceof Pt && q instanceof Pt) ? new Vec(p, q) : NaN, a, b); });
def('transform', [1, 1], 'l', A => isM(A) && A.r === A.c && (A.r === 2 || A.r === 3) ? new Xform(A) : NaN);
def('simplify expand factor', [1, 1], 'l', a => a);
def('zeta', [1, 1], 's', s => { if (s > 1 && E.cas && E.cas.zeta) { const v = E.cas.zeta(s); if (Number.isFinite(v)) return v; } const v = czeta(s); return isC(v) ? (Math.abs(v.im) < 1e-12 * Math.max(1, Math.abs(v.re)) ? v.re : NaN) : v; });
def('Gamma', [1, 1], 's', v => gamma(v));
/* ======================= signals & systems ======================= */
const TWO_PI = 2 * Math.PI;
const perOf = x => { const p = x * A() / TWO_PI; return p - Math.floor(p); };
def('step heaviside', [1, 1], 's', x => x >= 0 ? 1 : 0);
def('rect', [1, 1], 's', x => { const a = Math.abs(x); return a < 0.5 ? 1 : a === 0.5 ? 0.5 : 0; });
def('tri', [1, 1], 's', x => Math.max(0, 1 - Math.abs(x)));
def('sinc', [1, 1], 's', x => x === 0 ? 1 : Math.sin(Math.PI * x) / (Math.PI * x));
def('ramp', [1, 1], 's', x => x > 0 ? x : 0);
def('square', [1, 2], 's', (x, d = 0.5) => perOf(x) < d ? 1 : -1);
def('sawtooth', [1, 1], 's', x => 2 * perOf(x) - 1);
def('triangle', [1, 1], 's', x => 2 / Math.PI * Math.asin(Math.max(-1, Math.min(1, Math.sin(x * A())))));
def('cis', [1, 1], 'l', a => bc1g(v => num(v) ? C(Math.cos(v * A()), Math.sin(v * A())) : isC(v) ? cexp(cmul(I, cmul(v, A()))) : NaN, a));
def('phasor', [1, 2], 'l', (a, ph) => bc1g(z => {
  if (!sc(z)) return NaN;
  if (ph !== undefined) { if (!num(ph)) return NaN; z = cmul(z, C(Math.cos(ph * A()), Math.sin(ph * A()))); }
  const c = toC(z); return new Vec(new Pt(0, 0), new Pt(c.re, c.im));
}, a));
// in-place radix-2 FFT; sign −1 forward, +1 inverse (unscaled)
function fftIP(re, im, sign) {
  const n = re.length;
  for (let i = 1, j = 0; i < n; i++) { let b = n >> 1; for (; j & b; b >>= 1) j ^= b; j ^= b; if (i < j) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; } }
  for (let len = 2; len <= n; len <<= 1) {
    const ang = sign * 2 * Math.PI / len, wr = Math.cos(ang), wi = Math.sin(ang), h = len >> 1;
    for (let i = 0; i < n; i += len) {
      let cr = 1, ci = 0;
      for (let k = 0; k < h; k++) {
        const a = i + k, b = a + h, xr = re[b] * cr - im[b] * ci, xi = re[b] * ci + im[b] * cr;
        re[b] = re[a] - xr; im[b] = im[a] - xi; re[a] += xr; im[a] += xi;
        const t = cr * wr - ci * wi; ci = cr * wi + ci * wr; cr = t;
      }
    }
  }
}
function dftList(L, inv) {
  const n = L.length; if (!n || n > 8192) return NaN;
  const re = new Float64Array(n), im = new Float64Array(n);
  for (let i = 0; i < n; i++) { const c = toC(sc(L[i]) ? L[i] : NaN); re[i] = c.re; im[i] = c.im; }
  const s = inv ? 1 : -1, out = [];
  if ((n & (n - 1)) === 0) { fftIP(re, im, s); for (let k = 0; k < n; k++) out.push(inv ? C(re[k] / n, im[k] / n) : C(re[k], im[k])); return out; }
  for (let k = 0; k < n; k++) {
    let ar = 0, ai = 0;
    for (let m = 0; m < n; m++) { const t = s * 2 * Math.PI * ((k * m) % n) / n, c = Math.cos(t), sn = Math.sin(t); ar += re[m] * c - im[m] * sn; ai += re[m] * sn + im[m] * c; }
    out.push(inv ? C(ar / n, ai / n) : C(ar, ai));
  }
  return out;
}
def('fft dft', [1, 1], 'l', L => isArr(L) ? dftList(L, false) : NaN);
def('ifft idft', [1, 1], 'l', L => isArr(L) ? dftList(L, true) : NaN);

// Transforms whose first argument(s) are a function: a user function's name (fourier(x, ω)) or an
// expression in the transform variable (fourier(e^{-|t|}, ω)).
const XF = { fourier: [0], ifourier: [0], laplace: [0], conv: [0, 1], bodemag: [0], bodephase: [0], nyquist: [0], polezero: [0], poles: [0], zeros: [0] };
const XV = { fourier: ['t', 'x', 'tau'], ifourier: ['omega', 'w', 'x'], laplace: ['t', 'x', 'tau'], conv: ['t', 'x', 'tau'], bodemag: ['s', 'z'], bodephase: ['s', 'z'], nyquist: ['s', 'z'], polezero: ['s', 'z'], poles: ['s', 'z'], zeros: ['s', 'z'] };
const XFH = Object.create(null);
def('fourier ifourier laplace bodemag bodephase', [2, 2], 'x', () => NaN);
def('conv', [3, 3], 'x', () => NaN);
def('nyquist polezero poles zeros', [1, 1], 'x', () => NaN);
class PZ { constructor(poles, zeros) { this.poles = poles; this.zeros = zeros; } }
class NQ { constructor(f) { this.f = f; } }
const xfVar = (n, i) => (n.bv && n.bv[i]) || XV[n.n][0];
function fnArg(n, i, ctx) { // → (S, A) => (value => f(value))
  const a = n.args[i];
  if (a.t === 'fref') { const nm = a.n; return S => { const f = UF[nm]; return f ? (v => f(S, [v])) : (() => NaN); }; }
  const [c2, idx] = bind(ctx, xfVar(n, i)), body = compile(a, c2);
  return (S, A) => { const A2 = A ? A.slice() : []; return v => { A2[idx] = v; return body(S, A2); }; };
}
function argAst(n, i, ctx) { // the function's body as an AST in its own variable, plus a constant evaluator
  const a = n.args[i];
  if (a.t === 'fref') { const d = DEFS[a.n]; if (!d || d.params.length !== 1) return null; return { node: d.body, v: d.params[0], ev: () => node => compile(node)(S, []) }; }
  return { node: a, v: xfVar(n, i), ev: (S2, A2) => node => compile(node, ctx)(S2, A2) };
}
const SIGP = [0.3183, 1.4142, -0.7071, 2.718, -3.1416];
const sigOf = g => { let s = ''; for (const t of SIGP) { let v; try { v = g(t); } catch (e) { v = NaN; } s += (isC(v) ? v.re + ',' + v.im : v) + ';'; } return s; };
const Cn = (re, im) => C(re, Math.abs(im) <= 1e-10 * Math.max(1e-3, Math.abs(re)) ? 0 : im);
const cplxOf = v => isC(v) ? v : num(v) ? new Cx(v, 0) : new Cx(NaN, NaN);
// Y(w) = Σ d·g(a + n d)·e^{sign·i·w·(a + n d)}, sampled on N points, zero-padded to P, evaluated by FFT
function spectrum(g, a, d, N, P, sign) {
  const re = new Float64Array(P), im = new Float64Array(P);
  for (let n = 0; n < N; n++) { const c = cplxOf(g(a + n * d)); if (isFinite(c.re) && isFinite(c.im)) { re[n] = c.re; im[n] = c.im; } }
  fftIP(re, im, sign);
  const dw = 2 * Math.PI / (P * d), yr = new Float64Array(P), yi = new Float64Array(P);
  for (let k = 0; k < P; k++) {
    const kk = k < P / 2 ? k : k - P, w = kk * dw, j = kk + P / 2;
    const cr = Math.cos(sign * w * a) * d, ci = Math.sin(sign * w * a) * d;
    yr[j] = re[k] * cr - im[k] * ci; yi[j] = re[k] * ci + im[k] * cr;
  }
  return w => {
    if (!num(w) || !isFinite(w)) return NaN;
    const f = w / dw + P / 2, k = Math.floor(f); if (k < 0 || k >= P - 1) return 0;
    const u = f - k; return Cn(yr[k] * (1 - u) + yr[k + 1] * u, yi[k] * (1 - u) + yi[k + 1] * u);
  };
}
// A transform's input that names a user function or uses only constants/variables can only change
// on re-analysis, so it is keyed by the analysis generation instead of being re-sampled per call.
const argKeyer = (n, i, ctx) => { const a = n.args[i]; if (a.t === 'fref' || ![...freeVars(a).vars].some(v => v !== xfVar(n, i) && ctx && ctx.P.has(v))) return () => E.gen; return f => sigOf(f); };
function cachedBy(build, keyer) { let key = null, val = null; return (g, ...rest) => { const k = keyer ? keyer(g) : sigOf(g); if (k !== key) { key = k; val = build(g, ...rest); } return val; }; }
XFH.fourier = (n, ctx) => {
  const g = fnArg(n, 0, ctx), w = compile(n.args[1], ctx), T = 32, N = 8192;
  const get = cachedBy(f => spectrum(f, -T, 2 * T / N, N, 32768, -1), argKeyer(n, 0, ctx));
  return (S, A) => { const X = get(g(S, A)); return bc1g(v => num(v) ? X(v) : NaN, w(S, A)); };
};
XFH.ifourier = (n, ctx) => {
  const g = fnArg(n, 0, ctx), t = compile(n.args[1], ctx), W = 256, N = 8192;
  const get = cachedBy(f => { const s = spectrum(f, -W, 2 * W / N, N, 32768, 1); return v => cdiv(s(v), 2 * Math.PI); }, argKeyer(n, 0, ctx));
  return (S, A) => { const x = get(g(S, A)); return bc1g(v => num(v) ? x(v) : NaN, t(S, A)); };
};
XFH.conv = (n, ctx) => {
  const g1 = fnArg(n, 0, ctx), g2 = fnArg(n, 1, ctx), t = compile(n.args[2], ctx), T = 16, N = 4096, P = 8192, d = 2 * T / N;
  let key = null, yr = null, yi = null; const k1 = argKeyer(n, 0, ctx), k2 = argKeyer(n, 1, ctx);
  return (S, A) => {
    const f = g1(S, A), h = g2(S, A), k = k1(f) + '|' + k2(h);
    if (k !== key) {
      key = k; const ar = new Float64Array(P), ai = new Float64Array(P), br = new Float64Array(P), bi = new Float64Array(P);
      for (let m = 0; m < N; m++) { const u = -T + m * d, p = cplxOf(f(u)), q = cplxOf(h(u)); if (isFinite(p.re) && isFinite(p.im)) { ar[m] = p.re; ai[m] = p.im; } if (isFinite(q.re) && isFinite(q.im)) { br[m] = q.re; bi[m] = q.im; } }
      fftIP(ar, ai, -1); fftIP(br, bi, -1);
      for (let m = 0; m < P; m++) { const r = ar[m] * br[m] - ai[m] * bi[m], i = ar[m] * bi[m] + ai[m] * br[m]; ar[m] = r; ai[m] = i; }
      fftIP(ar, ai, 1); yr = ar.map(v => v * d / P); yi = ai.map(v => v * d / P);
    }
    return bc1g(v => { if (!num(v)) return NaN; const f2 = (v + 2 * T) / d, m = Math.floor(f2); if (m < 0 || m >= 2 * N - 2) return 0; const u = f2 - m; return Cn(yr[m] * (1 - u) + yr[m + 1] * u, yi[m] * (1 - u) + yi[m + 1] * u); }, t(S, A));
  };
};

/* ---- Laplace transform: exact for sums of c·tᵏ·e^{λt}·u(t−τ) (covers polynomials, exponentials,
   sin/cos/sinh/cosh, steps, ramps, rect, tri and time shifts), numeric otherwise ---- */
const vIn = (n, v) => freeVars(n).vars.has(v);
const ONE_T = { c: 1, k: 0, lam: 0, tau: 0 };
const fnN = (nm, a) => ({ t: 'fn', n: nm, args: [a], paren: true });
const plusN = (a, b) => ({ t: 'bin', op: '+', a, b }), minusN = (a, b) => ({ t: 'bin', op: '-', a, b }), timesN = (a, b) => ({ t: 'bin', op: '*', a, b });
function lapMul(a, b) {
  if (a.length * b.length > 600) return null;
  const out = [];
  for (const p of a) for (const q of b) out.push({ c: cmul(p.c, q.c), k: p.k + q.k, lam: cadd(p.lam, q.lam), tau: Math.max(p.tau, q.tau) });
  return out;
}
function linOf(n, v, ev) { // n = α·v + β → [α, β]
  const d = lapDec(n, v, ev); if (!d) return null;
  let al = 0, be = 0;
  for (const q of d) { if (q.tau || cabs(q.lam) > 0 || q.k > 1) return null; if (q.k === 1) al = cadd(al, q.c); else be = cadd(be, q.c); }
  return [al, be];
}
function lapDec(n, v, ev, depth = 0) {
  if (!n || depth > 80) return null;
  const R = x => lapDec(x, v, ev, depth + 1), neg = L => L && L.map(q => ({ ...q, c: cmul(-1, q.c) }));
  if (!vIn(n, v)) { const c = ev(n); return sc(c) && isFinite(cabs(c)) ? [{ ...ONE_T, c }] : null; }
  switch (n.t) {
    case 'var': return [{ ...ONE_T, k: 1 }];
    case 'group': return R(n.a);
    case 'neg': return neg(R(n.a));
    case 'call': {
      const d = DEFS[n.n]; if (!d || d.params.length !== n.args.length || n.primes || n.ord) return null;
      return R(subst(d.body, new Map(d.params.map((p, i) => [p, { t: 'group', a: n.args[i] }]))));
    }
    case 'bin': {
      if (n.op === '+' || n.op === '-') { const a = R(n.a), b = R(n.b); if (!a || !b) return null; return a.concat(n.op === '+' ? b : neg(b)); }
      if (n.op === '*') { const a = R(n.a), b = a && R(n.b); return a && b ? lapMul(a, b) : null; }
      if (n.op === '/') { if (vIn(n.b, v)) return null; const a = R(n.a), c = ev(n.b); return a && sc(c) ? a.map(q => ({ ...q, c: cdiv(q.c, c) })) : null; }
      if (n.op === '^') {
        if (!vIn(n.b, v)) {
          const p = ev(n.b); if (!(num(p) && Number.isInteger(p) && p >= 0 && p <= 12)) return null;
          const a = R(n.a); if (!a) return null; let r = [ONE_T]; for (let i = 0; i < p && r; i++) r = lapMul(r, a); return r;
        }
        if (vIn(n.a, v)) return null;
        const base = ev(n.a), lin = linOf(n.b, v, ev); if (!lin || !num(base) || !(base > 0)) return null;
        const lb = Math.log(base); return [{ ...ONE_T, c: cexp(cmul(lin[1], lb)), lam: cmul(lin[0], lb) }];
      }
      return null;
    }
    case 'fn': {
      if (n.args.length !== 1) return null;
      const a0 = n.args[0], nm = n.n;
      if (nm === 'exp') { const lin = linOf(a0, v, ev); return lin && [{ ...ONE_T, c: cexp(lin[1]), lam: lin[0] }]; }
      if (nm === 'sin' || nm === 'cos' || nm === 'sinh' || nm === 'cosh') {
        const lin = linOf(a0, v, ev); if (!lin) return null;
        let [al, be] = lin; const trig = nm === 'sin' || nm === 'cos';
        if (trig) { al = cmul(al, cmul(I, E.ANG)); be = cmul(be, cmul(I, E.ANG)); }
        const s = nm === 'sin' || nm === 'sinh' ? -1 : 1, k = trig && s < 0 ? cdiv(1, cmul(2, I)) : 0.5;
        return [{ ...ONE_T, c: cmul(k, cexp(be)), lam: al }, { ...ONE_T, c: cmul(cmul(s, k), cexp(cmul(-1, be))), lam: cmul(-1, al) }];
      }
      if (nm === 'step' || nm === 'heaviside') {
        const lin = linOf(a0, v, ev); if (!lin || !num(lin[0]) || !num(lin[1])) return null;
        const [al, be] = lin;
        if (al > 0) return [{ ...ONE_T, tau: Math.max(0, -be / al) }];
        if (al === 0) return be >= 0 ? [ONE_T] : [];
        const t0 = be / -al; return t0 <= 0 ? [] : [ONE_T, { ...ONE_T, c: -1, tau: t0 }];
      }
      if (nm === 'rect') return R(minusN(fnN('step', plusN(a0, N(0.5))), fnN('step', minusN(a0, N(0.5)))));
      if (nm === 'ramp') return R(timesN({ t: 'group', a: a0 }, fnN('step', a0)));
      if (nm === 'tri') return R(plusN(minusN(fnN('ramp', plusN(a0, N(1))), timesN(N(2), fnN('ramp', a0))), fnN('ramp', minusN(a0, N(1)))));
      return null;
    }
  }
  return null;
}
const binom = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; };
const fact = n => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
// F(s) = Σ c·e^{−τs}/(s−λ)^{j+1}
function lapTerms(terms) {
  const out = [];
  const add = (tau, j, lam, c) => { const q = out.find(o => Math.abs(o.tau - tau) < 1e-12 && o.j === j && cabs(csub2(o.lam, lam)) < 1e-12); if (q) q.c = cadd(q.c, c); else out.push({ tau, j, lam, c }); };
  for (const q of terms) {
    if (!q.tau) { add(0, q.k, q.lam, cmul(q.c, fact(q.k))); continue; }
    const base = cmul(q.c, cexp(cmul(q.lam, q.tau)));
    for (let j = 0; j <= q.k; j++) add(q.tau, j, q.lam, cmul(base, binom(q.k, j) * Math.pow(q.tau, q.k - j) * fact(j)));
  }
  return out.filter(o => cabs(o.c) > 1e-13);
}
const csub2 = (a, b) => cadd(a, cmul(-1, b));
const cpowi = (z, k) => { let r = 1; for (let i = 0; i < k; i++) r = cmul(r, z); return r; };
// polynomials: arrays of complex coefficients, ascending powers
const pTrim = p => { const m = Math.max(1e-300, ...p.map(cabs)); let n = p.length; while (n > 1 && cabs(p[n - 1]) <= 1e-12 * m) n--; return p.slice(0, n); };
const pAdd = (a, b) => { const r = []; for (let i = 0; i < Math.max(a.length, b.length); i++) r.push(cadd(a[i] ?? 0, b[i] ?? 0)); return r; };
const pMul = (a, b) => { const r = new Array(a.length + b.length - 1).fill(0); for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) r[i + j] = cadd(r[i + j], cmul(a[i], b[j])); return r; };
const pScale = (a, c) => a.map(x => cmul(x, c));
function pRoots(p) { // Durand–Kerner
  p = pTrim(p); const n = p.length - 1; if (n < 1) return [];
  if (n > 40) return [];
  const lead = toC(p[n]), q = p.map(x => cdiv(x, lead));
  const ev = z => { let r = 1; for (let i = n - 1; i >= 0; i--) r = cadd(cmul(r, z), q[i]); return r; };
  let z = []; const R0 = 1 + Math.max(...q.slice(0, n).map(cabs));
  for (let i = 0; i < n; i++) z.push(C(R0 * 0.9 * Math.cos(2 * Math.PI * i / n + 0.4), R0 * 0.9 * Math.sin(2 * Math.PI * i / n + 0.4)));
  for (let it = 0; it < 800; it++) {
    let mv = 0;
    z = z.map((zi, i) => { let d = 1; for (let j = 0; j < n; j++) if (j !== i) d = cmul(d, csub2(zi, z[j])); const dz = cdiv(ev(zi), d); mv = Math.max(mv, cabs(dz)); return csub2(zi, dz); });
    if (mv < 1e-14) break;
  }
  return z.map(r => { const c = toC(r); const sc0 = Math.max(1, cabs(r)); return C(Math.abs(c.re) < 1e-9 * sc0 ? 0 : c.re, Math.abs(c.im) < 1e-7 * sc0 ? 0 : c.im); });
}
// rational form P/Q of an s-domain expression (delays e^{−τs} are kept aside in `delay`)
function ratOf(n, v, ev, depth = 0) {
  if (!n || depth > 80) return null;
  const R = x => ratOf(x, v, ev, depth + 1);
  if (!vIn(n, v)) { const c = ev(n); return sc(c) && isFinite(cabs(c)) ? { P: [c], Q: [1], delay: 0 } : null; }
  switch (n.t) {
    case 'var': return { P: [0, 1], Q: [1], delay: 0 };
    case 'group': return R(n.a);
    case 'neg': { const a = R(n.a); return a && { ...a, P: pScale(a.P, -1) }; }
    case 'call': {
      const d = DEFS[n.n]; if (!d || d.params.length !== n.args.length || n.primes || n.ord) return null;
      return R(subst(d.body, new Map(d.params.map((p, i) => [p, { t: 'group', a: n.args[i] }]))));
    }
    case 'bin': {
      const a = R(n.a), b = a && R(n.b); if (!a || !b) return null;
      if (n.op === '+' || n.op === '-') { if (Math.abs(a.delay - b.delay) > 1e-12) return null; const bp = n.op === '-' ? pScale(b.P, -1) : b.P; return { P: pTrim(pAdd(pMul(a.P, b.Q), pMul(bp, a.Q))), Q: pTrim(pMul(a.Q, b.Q)), delay: a.delay }; }
      if (n.op === '*') return { P: pMul(a.P, b.P), Q: pMul(a.Q, b.Q), delay: a.delay + b.delay };
      if (n.op === '/') return { P: pMul(a.P, b.Q), Q: pMul(a.Q, b.P), delay: a.delay - b.delay };
      if (n.op === '^') {
        if (vIn(n.b, v)) { if (vIn(n.a, v) || !(n.a.t === 'var' && n.a.n === 'e')) return null; const lin = linOf(n.b, v, ev); if (!lin || !num(lin[0])) return null; return { P: [cexp(lin[1])], Q: [1], delay: -lin[0] }; }
        if (b.P.length !== 1 || b.Q.length !== 1) return null;
        const p = cdiv(b.P[0], b.Q[0]); if (!(num(p) && Number.isInteger(p) && Math.abs(p) <= 16)) return null;
        let P = [1], Q = [1]; for (let i = 0; i < Math.abs(p); i++) { P = pMul(P, a.P); Q = pMul(Q, a.Q); }
        return p >= 0 ? { P, Q, delay: a.delay * p } : { P: Q, Q: P, delay: a.delay * p };
      }
      return null;
    }
    case 'fn': {
      if (n.n === 'exp' && n.args.length === 1) { const lin = linOf(n.args[0], v, ev); if (!lin || !num(lin[0])) return null; return { P: [cexp(lin[1])], Q: [1], delay: -lin[0] }; }
      if (n.n === 'laplace' && n.args[1].t === 'var' && n.args[1].n === v) {
        const info = argAst(n, 0, mkCtx()); if (!info) return null;
        const terms = lapDec(info.node, info.v, n.args[0].t === 'fref' ? info.ev() : info.ev(S, [])); if (!terms) return null;
        const F = lapTerms(terms); if (!F.length) return { P: [0], Q: [1], delay: 0 };
        if (F.some(o => Math.abs(o.tau - F[0].tau) > 1e-12)) return null;
        const r = groupRational(F); return { ...r, delay: F[0].tau };
      }
      return null;
    }
  }
  return null;
}
function groupRational(F) { // Σ c/(s−λ)^{j+1} → P/Q
  const poles = []; for (const o of F) { const p = poles.find(q => cabs(csub2(q.lam, o.lam)) < 1e-12); if (p) p.m = Math.max(p.m, o.j + 1); else poles.push({ lam: o.lam, m: o.j + 1 }); }
  let Q = [1]; for (const p of poles) for (let i = 0; i < p.m; i++) Q = pMul(Q, [cmul(-1, p.lam), 1]);
  let P = [0];
  for (const o of F) {
    let part = [o.c];
    for (const p of poles) { const k = p.m - (cabs(csub2(p.lam, o.lam)) < 1e-12 ? o.j + 1 : 0); for (let i = 0; i < k; i++) part = pMul(part, [cmul(-1, p.lam), 1]); }
    P = pAdd(P, part);
  }
  return { P: pTrim(P), Q: pTrim(Q) };
}
// latex helpers
function numTex(x) {
  if (!isFinite(x)) return '\\infty';
  const a = Math.abs(x), r = Math.round(a);
  let s = Math.abs(a - r) < 1e-9 * Math.max(1, a) ? String(r) : (E.cas && E.cas.exactNumber ? E.cas.exactNumber(a) : null);
  if (!s || s.length > 28) s = String(+a.toPrecision(6));
  return (x < 0 ? '-' : '') + s;
}
function cTex(z) {
  const c = toC(z), re = Math.abs(c.re) < 1e-10 ? 0 : c.re, im = Math.abs(c.im) < 1e-10 ? 0 : c.im;
  if (!im) return numTex(re);
  const it = Math.abs(im) === 1 ? 'j' : numTex(Math.abs(im)) + 'j';
  return re ? `${numTex(re)}${im < 0 ? '-' : '+'}${it}` : `${im < 0 ? '-' : ''}${it}`;
}
function polyTex(p, v) {
  p = pTrim(p); const real = p.every(c => Math.abs(toC(c).im) < 1e-9 * Math.max(1, cabs(c)));
  let s = '';
  for (let d = p.length - 1; d >= 0; d--) {
    const c = p[d]; if (cabs(c) < 1e-11) continue;
    const pw = d === 0 ? '' : d === 1 ? v : `${v}^{${d}}`;
    if (real) {
      const x = toC(c).re, a = Math.abs(x);
      const co = d && Math.abs(a - 1) < 1e-12 ? '' : numTex(a);
      s += (x < 0 ? '-' : s ? '+' : '') + co + pw;
    } else s += (s ? '+' : '') + `\\left(${cTex(c)}\\right)` + pw;
  }
  return s || '0';
}
function ratTex(P, Q, v) {
  P = pTrim(P); Q = pTrim(Q);
  const lq = toC(Q[Q.length - 1]); if (cabs(lq) > 0) { P = P.map(c => cdiv(c, lq)); Q = Q.map(c => cdiv(c, lq)); }
  const pt = polyTex(P, v);
  if (Q.length === 1) return pt;
  return `\\frac{${pt}}{${polyTex(Q, v)}}`;
}
function lapModel(info, S2, A2, f) {
  let terms = null;
  try { terms = lapDec(info.node, info.v, info.ev(S2, A2)); } catch (e) { terms = null; }
  if (terms) {
    const F = lapTerms(terms);
    const ev = s => { if (!sc(s)) return NaN; let r = 0; for (const o of F) { let t = cdiv(o.c, cpowi(csub2(s, o.lam), o.j + 1)); if (o.tau) t = cmul(t, cexp(cmul(-o.tau, s))); r = cadd(r, t); } return r; };
    const taus = [...new Set(F.map(o => o.tau))].sort((a, b) => a - b);
    let tex = '';
    for (const tau of taus) {
      const g = F.filter(o => o.tau === tau), { P, Q } = groupRational(g);
      let part = ratTex(P, Q, 's'), negp = false;
      if (part.startsWith('-') && !part.startsWith('-\\frac') && !/[+-]/.test(part.slice(1))) { negp = true; part = part.slice(1); }
      else if (part.startsWith('\\frac{-') && !/[+-]/.test(part.slice(7, part.indexOf('}{')))) { negp = true; part = '\\frac{' + part.slice(7); }
      if (tau) { const e = `e^{-${numTex(tau)}s}`; part = part === '1' ? e : part.startsWith('\\frac{1}{') ? '\\frac{' + e + '}{' + part.slice(9) : part + e; }
      tex += (negp ? '-' : tex ? '+' : '') + part;
    }
    return { ev, tex: tex || '0', terms: F };
  }
  // numeric: composite Simpson on [0, 40]
  const M = 600, h = 40 / M, w = new Float64Array(M + 1), fr = new Float64Array(M + 1), fi = new Float64Array(M + 1);
  for (let k = 0; k <= M; k++) { const c = cplxOf(f(k * h)); fr[k] = isFinite(c.re) ? c.re : 0; fi[k] = isFinite(c.im) ? c.im : 0; w[k] = (k === 0 || k === M ? 1 : k % 2 ? 4 : 2) * h / 3; }
  const ev = s => {
    if (!sc(s)) return NaN; const z = toC(s);
    const m = Math.exp(-z.re * h), sr = m * Math.cos(-z.im * h), si = m * Math.sin(-z.im * h);
    let er = 1, ei = 0, ar = 0, ai = 0;
    for (let k = 0; k <= M; k++) { const wr = w[k] * er, wi = w[k] * ei; ar += fr[k] * wr - fi[k] * wi; ai += fr[k] * wi + fi[k] * wr; const t = er * sr - ei * si; ei = er * si + ei * sr; er = t; }
    return C(ar, ai);
  };
  return { ev, tex: null, terms: null };
}
XFH.laplace = (n, ctx) => {
  const g = fnArg(n, 0, ctx), sv = compile(n.args[1], ctx), info = argAst(n, 0, ctx), keyer = argKeyer(n, 0, ctx);
  let key = null, model = null;
  return (S2, A2) => {
    const f = g(S2, A2), k = keyer(f);
    if (k !== key || !model) { key = k; model = info ? lapModel(info, S2, A2, f) : lapModel({ node: null, ev: () => null }, S2, A2, f); }
    return bc1g(model.ev, sv(S2, A2));
  };
};
E.laplaceTex = (node, params) => { // latex of F(s) for a row whose expression is laplace(f, s)
  if (!node || node.t !== 'fn' || node.n !== 'laplace') return null;
  const ctx = mkCtx(); (params || []).forEach((p, i) => ctx.P.set(p, i)); ctx.n = (params || []).length;
  const A2 = (params || []).map(() => NaN), info = argAst(node, 0, ctx); if (!info) return null;
  const f = fnArg(node, 0, ctx)(S, A2), m = lapModel(info, S, A2, f);
  return m.tex;
};
// s-domain systems
function sysModel(n, ctx) { // → (S, A) => { H(s), rat|null }
  const g = fnArg(n, 0, ctx), info = argAst(n, 0, ctx), keyer = argKeyer(n, 0, ctx);
  let key = null, rat = null;
  return (S2, A2) => {
    const f = g(S2, A2), k = keyer(z => f(C(0.1 * z, z)));
    if (k !== key) {
      key = k; rat = null;
      try {
        const r = info && ratOf(info.node, info.v, n.args[0].t === 'fref' ? info.ev() : info.ev(S2, A2));
        if (r) {
          const P = pTrim(r.P), Q = pTrim(r.Q); let zs = pRoots(P), ps = pRoots(Q);
          // cancel common roots
          const keepZ = [];
          for (const z of zs) { const i = ps.findIndex(p => cabs(csub2(p, z)) < 1e-6 * Math.max(1, cabs(z))); if (i >= 0) ps.splice(i, 1); else keepZ.push(z); }
          const K = cdiv(P[P.length - 1], Q[Q.length - 1]);
          rat = { zeros: keepZ, poles: ps, K, delay: r.delay };
        }
      } catch (e) { rat = null; }
    }
    return { H: f, rat };
  };
}
const ang = (w, r) => { const c = toC(r); return c.re < 0 ? Math.atan((w - c.im) / -c.re) : c.re > 0 ? Math.PI - Math.atan((w - c.im) / c.re) : (w >= c.im ? Math.PI / 2 : -Math.PI / 2); };
XFH.bodemag = (n, ctx) => {
  const m = sysModel(n, ctx), w = compile(n.args[1], ctx);
  return (S2, A2) => { const { H } = m(S2, A2); return bc1g(x => num(x) ? 20 * Math.log10(cabs(H(C(0, x)))) : NaN, w(S2, A2)); };
};
XFH.bodephase = (n, ctx) => {
  const m = sysModel(n, ctx), w = compile(n.args[1], ctx);
  return (S2, A2) => {
    const { H, rat } = m(S2, A2);
    return bc1g(x => {
      if (!num(x)) return NaN;
      if (rat) { let p = carg(rat.K) - rat.delay * x; for (const z of rat.zeros) p += ang(x, z); for (const q of rat.poles) p -= ang(x, q); return p * 180 / Math.PI; }
      return carg(H(C(0, x))) * 180 / Math.PI;
    }, w(S2, A2));
  };
};
XFH.nyquist = (n, ctx) => { const m = sysModel(n, ctx); return (S2, A2) => { const { H } = m(S2, A2); return new NQ(w => H(C(0, w))); }; };
XFH.polezero = (n, ctx) => { const m = sysModel(n, ctx); return (S2, A2) => { const { rat } = m(S2, A2); return rat ? new PZ(rat.poles, rat.zeros) : NaN; }; };
XFH.poles = (n, ctx) => { const m = sysModel(n, ctx); return (S2, A2) => { const { rat } = m(S2, A2); return rat ? rat.poles.slice() : NaN; }; };
XFH.zeros = (n, ctx) => { const m = sysModel(n, ctx); return (S2, A2) => { const { rat } = m(S2, A2); return rat ? rat.zeros.slice() : NaN; }; };
E.PZ = PZ; E.NQ = NQ;
const INVERSE = { sin: 'arcsin', cos: 'arccos', tan: 'arctan', sec: 'arcsec', csc: 'arccsc', cot: 'arccot', sinh: 'arcsinh', cosh: 'arccosh', tanh: 'arctanh', sech: 'arcsech', csch: 'arccsch', coth: 'arccoth' };
const FN_NAMES = Object.keys(FN).filter(n => n !== 'logbase' && n !== 'factorial' && n !== 'gamma');
E.FN_NAMES = FN_NAMES;

/* ======================= LaTeX lexer ======================= */
function matchBrace(s, i) { // s[i]==='{'
  let d = 0;
  for (let j = i; j < s.length; j++) {
    if (s[j] === '\\') { j++; continue; }
    if (s[j] === '{') d++; else if (s[j] === '}') { d--; if (!d) return j; }
  }
  throw new PErr('Missing }');
}
function lex(src) {
  const s = src, T = [];
  let i = 0;
  const ws = () => { while (i < s.length && (s[i] === ' ' || s[i] === '\t' || s[i] === '\n' || s[i] === '~' && false)) i++; while (s.startsWith('\\ ', i) || s.startsWith('\\,', i) || s.startsWith('\\;', i) || s.startsWith('\\:', i) || s.startsWith('\\!', i) || s.startsWith('\\quad', i) || s[i] === ' ') { i += s[i] === ' ' ? 1 : s.startsWith('\\quad', i) ? 5 : 2; } };
  function readArg() {
    ws();
    if (s[i] === '{') { const j = matchBrace(s, i); const r = s.slice(i + 1, j); i = j + 1; return r; }
    if (s[i] === '\\') { let j = i + 1; if (/[a-zA-Z]/.test(s[j] || '')) { while (j < s.length && /[a-zA-Z]/.test(s[j])) j++; } else j++; const r = s.slice(i, j); i = j; return r; }
    if (i >= s.length) throw new PErr('Incomplete expression');
    return s[i++];
  }
  function readName() { let j = i; while (j < s.length && /[a-zA-Z]/.test(s[j])) j++; if (j === i) j = i + 1; const n = s.slice(i, j); i = j; return n; }
  function subPrimes(tok) {
    ws();
    if (s[i] === '_') { i++; const a = readArg().replace(/\s+/g, ''); if (!/^[a-zA-Z0-9]+$/.test(a)) throw new PErr('Subscripts can only contain letters and numbers'); tok.v += '_' + a; ws(); }
    let pr = 0; while (s[i] === "'") { pr++; i++; } if (pr) tok.primes = pr;
    return tok;
  }
  function limits() { const o = {}; for (let k = 0; k < 2; k++) { ws(); if (s[i] === '_') { i++; o.lo = readArg(); } else if (s[i] === '^') { i++; o.hi = readArg(); } } return o; }
  const push = (...a) => T.push(...a);
  function pushLim() {
    ws(); if (s[i] !== '_') throw new PErr('Limits look like lim_{x→a} f(x)');
    i++; let sub = readArg(), side = 0;
    const m = /\^\s*(?:\{\s*([+-])\s*\}|([+-]))\s*$/.exec(sub); if (m) { side = (m[1] || m[2]) === '+' ? 1 : -1; sub = sub.slice(0, m.index); }
    const tk = lex(sub), k = tk.findIndex(t => t.type === 'op' && t.v === '->');
    if (k !== 1 || tk[0].type !== 'id') throw new PErr('Limits look like lim_{x→a} f(x)');
    push({ type: 'lim', v: tk[0].v, to: tk.slice(2), side });
  }
  const op = v => ({ type: 'op', v });
  while (i < s.length) {
    const c = s[i];
    if (c === ' ' || c === '\n' || c === '\t') { i++; continue; }
    if (/[0-9]/.test(c) || (c === '.' && /[0-9]/.test(s[i + 1] || ''))) {
      let j = i; while (j < s.length && /[0-9]/.test(s[j])) j++;
      if (s[j] === '.' && s[j + 1] !== '.') { j++; while (j < s.length && /[0-9]/.test(s[j])) j++; }
      const str = s.slice(i, j); push({ type: 'num', v: parseFloat(str), s: str }); i = j; continue;
    }
    if (s.startsWith('...', i)) { push(op('...')); i += 3; continue; }
    if (c === '.') { push(op('.')); i++; continue; }
    if (/[a-zA-Z]/.test(c)) { i++; push(subPrimes({ type: 'id', v: c })); continue; }
    if (c === '\\') {
      i++;
      const name = readName();
      switch (name) {
        case 'frac': {
          const a = readArg(), b = readArg();
          const m = /^d\s*(\\theta|[a-zA-Z])$/.exec(b.trim());
          if (a.trim() === 'd' && m) { push({ type: 'ddx', v: m[1] === '\\theta' ? 'theta' : m[1] }); break; }
          const mA = /^d\s*\^\s*(?:\{(.*)\}|(\w))$/.exec(a.trim()), mB = /^d\s*(\\theta|[a-zA-Z])\s*\^\s*(?:\{(.*)\}|(\w))$/.exec(b.trim());
          if (mA && mB) { push({ type: 'ddx', v: mB[1] === '\\theta' ? 'theta' : mB[1], ord: lex(mA[1] !== undefined ? mA[1] : mA[2]) }); break; }
          push(op('('), op('('), ...lex(a), op(')'), op('/'), op('('), ...lex(b), op(')'), op(')'));
          break;
        }
        case 'dfrac': case 'tfrac': { const a = readArg(), b = readArg(); push(op('('), op('('), ...lex(a), op(')'), op('/'), op('('), ...lex(b), op(')'), op(')')); break; }
        case 'sqrt': {
          ws();
          if (s[i] === '[') { let d = 0, j = i; for (; j < s.length; j++) { if (s[j] === '[') d++; else if (s[j] === ']') { d--; if (!d) break; } } const n = s.slice(i + 1, j); i = j + 1; const a = readArg(); push({ type: 'fn', v: 'nthroot' }, op('('), ...lex(a), op(','), ...lex(n), op(')')); }
          else { const a = readArg(); push({ type: 'fn', v: 'sqrt' }, op('('), ...lex(a), op(')')); }
          break;
        }
        case 'left': case 'right': {
          ws(); let d = s[i];
          if (d === '\\') { i++; const n = readName(); d = n === '{' ? '{' : n === '}' ? '}' : n === 'lbrace' ? '{' : n === 'rbrace' ? '}' : n === '|' || n === 'vert' ? '|' : n === 'langle' ? '(' : n === 'rangle' ? ')' : n; } else i++;
          if (d === '.') break;
          if (d === '|') push(op(name === 'left' ? 'absL' : 'absR'));
          else push(op(d));
          break;
        }
        case 'cdot': case 'ast': push(op('*')); break;
        case 'times': push({ type: 'op', v: '*', cross: true }); break;
        case 'div': push(op('/')); break;
        case 'le': case 'leq': case 'leqslant': push(op('<=')); break;
        case 'ge': case 'geq': case 'geqslant': push(op('>=')); break;
        case 'lt': push(op('<')); break;
        case 'gt': push(op('>')); break;
        case 'sim': push(op('~')); break;
        case 'to': case 'rightarrow': push(op('->')); break;
        case 'infty': case 'infinity': push({ type: 'num', v: Infinity, s: '∞' }); break;
        case 'ldots': case 'dots': case 'cdots': push(op('...')); break;
        case '{': push(op('{')); break;
        case '}': push(op('}')); break;
        case '%': push(op('%')); break;
        case ',': case ';': case ':': case '!': case ' ': case 'quad': case 'qquad': break;
        case 'operatorname': case 'mathrm': case 'text': case 'textrm': {
          const n = readArg().replace(/\s+/g, '');
          if (name !== 'operatorname' && n === 'd') { push(subPrimes({ type: 'id', v: 'd' })); break; }
          if (n === 'lim') { pushLim(); break; }
          if (FN[n] || n === 'pdf' || n === 'cdf') { const t = { type: 'fn', v: n }; ws(); if (s[i] === '_' && n === 'log') { i++; t.base = lex(readArg()); } push(t); }
          else if (n.length === 1) push(subPrimes({ type: 'id', v: n }));
          else throw new PErr(`'${n}' is not a function`);
          break;
        }
        case 'int': { const l = limits(); const lo = (l.lo || '').trim(), hi = (l.hi || '').trim(); if (!lo && !hi) { push({ type: 'int', lo: null, hi: null }); break; } if (!lo || !hi) throw new PErr('Definite integrals need both bounds (leave both empty for an indefinite integral)'); push({ type: 'int', lo: lex(lo), hi: lex(hi) }); break; }
        case 'lim': { pushLim(); break; }
        case 'sum': case 'prod': { const l = limits(); if (l.lo === undefined || l.hi === undefined) throw new PErr(`${name === 'sum' ? 'Sums' : 'Products'} need lower and upper bounds`); push({ type: name, lo: lex(l.lo), hi: lex(l.hi) }); break; }
        case 'prime': break;
        default:
          if (GREEK.includes(name)) { push(subPrimes({ type: 'id', v: name.replace(/^var/, '') })); break; }
          if (FN[name]) { const t = { type: 'fn', v: name }; ws(); if (s[i] === '_' && name === 'log') { i++; t.base = lex(readArg()); } push(t); break; }
          throw new PErr(`Unknown command \\${name}`);
      }
      continue;
    }
    if (c === '^') { i++; const a = readArg(); push(op('^'), op('('), ...lex(a), op(')')); continue; }
    if (c === '_') throw new PErr('Subscripts must follow a letter');
    if (c === '{') { const j = matchBrace(s, i); const inner = s.slice(i + 1, j); i = j + 1; push(op('('), ...lex(inner), op(')')); continue; }
    if (c === '<' || c === '>') { if (s[i + 1] === '=') { push(op(c + '=')); i += 2; } else { push(op(c)); i++; } continue; }
    if (c === '-' && s[i + 1] === '>') { push(op('->')); i += 2; continue; }
    if ('+-*/()[],:=!|~'.includes(c)) { push(op(c)); i++; continue; }
    if (c === "'") throw new PErr('Primes must follow a function name');
    if (c === '"') throw new PErr('Unexpected "');
    throw new PErr(`Unexpected '${c}'`);
  }
  return T;
}

/* ======================= parser ======================= */
const CMP_OPS = ['=', '<', '>', '<=', '>=', '~'];
const CLOSERS = new Set([')', ']', '}', 'absR']);
function parseTokens(T, userFns) {
  let p = 0, absDepth = 0;
  const isOp = v => { const t = T[p]; return !!t && t.type === 'op' && t.v === v; };
  const next = () => T[p++];
  const need = () => { if (p >= T.length) throw new PErr('Incomplete expression'); };
  const expect = v => { if (!isOp(v)) throw new PErr(T[p] ? `Expected '${v === 'absR' ? '|' : v}'` : `Missing '${v === 'absR' ? '|' : v}'`); p++; };
  const startsPrimary = () => {
    const t = T[p]; if (!t) return false;
    if (t.type !== 'op') return true;
    return t.v === '(' || t.v === '{' || t.v === '[' || t.v === 'absL' || (t.v === '|' && absDepth === 0);
  };
  function cmp() {
    const items = [sum()], ops = [];
    while (T[p] && T[p].type === 'op' && CMP_OPS.includes(T[p].v)) { ops.push(next().v); need(); items.push(sum()); }
    return ops.length ? { t: 'cmp', ops, items } : items[0];
  }
  function sum() { let a = term(); while (isOp('+') || isOp('-')) { const o = next().v; need(); a = { t: 'bin', op: o, a, b: term() }; } return a; }
  function term() {
    let a = unary();
    for (;;) {
      if (isOp('*') || isOp('/')) { const tk = next(), o = tk.v; need(); a = { t: 'bin', op: o, a, b: unary() }; if (tk.cross) a.cross = true; }
      else if (startsPrimary()) a = { t: 'bin', op: '*', imp: true, a, b: power() };
      else break;
    }
    return a;
  }
  function unary() { if (isOp('-')) { next(); need(); return { t: 'neg', a: unary() }; } if (isOp('+')) { next(); return unary(); } return power(); }
  function power() {
    const base = postfix();
    if (isOp('^')) { next(); need(); return { t: 'bin', op: '^', a: base, b: unary() }; }
    return base;
  }
  function argChain() { // argument of a prefix operator written without parentheses
    need();
    let a = power();
    while (startsPrimary() && !['fn', 'int', 'sum', 'prod', 'ddx'].includes(T[p].type)) a = { t: 'bin', op: '*', imp: true, a, b: power() };
    return a;
  }
  function postfix() {
    let a = primary();
    for (;;) {
      if (isOp('!')) { next(); a = { t: 'fact', a }; }
      else if (isOp('%')) { next(); a = { t: 'bin', op: '/', a, b: { t: 'num', v: 100, s: '100' } }; }
      else if (isOp('[') && ['var', 'list', 'index', 'call', 'member'].includes(a.t)) {
        next(); const save = absDepth; absDepth = 0; let idx = listBody(']'); absDepth = save; if (idx.t === 'list' && idx.items.length === 1) idx = idx.items[0]; a = { t: 'index', a, i: idx };
      }
      else if (isOp('.') && T[p + 1] && T[p + 1].type !== 'num') {
        next(); const m = next(); if (!m) throw new PErr('Expected a property');
        const name = m.v;
        if (isOp('(')) { next(); a = { t: 'method', a, m: name, args: args() }; }
        else a = { t: 'member', a, m: name };
      }
      else break;
    }
    return a;
  }
  function args() { const save = absDepth; absDepth = 0; if (isOp(')')) { next(); absDepth = save; return []; } const L = [cmpOrSum()]; while (isOp(',')) { next(); L.push(cmpOrSum()); } absDepth = save; expect(')'); return L; }
  function cmpOrSum() { return cmp(); }
  function listBody(close) {
    if (isOp(close)) { next(); return { t: 'list', items: [] }; }
    const items = [];
    for (;;) {
      if (isOp('...')) { next(); items.push({ t: 'ellipsis' }); if (isOp(',')) { next(); continue; } if (isOp(close)) { next(); break; } continue; }
      items.push(cmp());
      if (isOp('...')) continue;
      if (isOp(',')) { next(); continue; }
      expect(close); break;
    }
    const ei = items.findIndex(x => x.t === 'ellipsis');
    if (ei < 0) return items.length === 1 && items[0].t === 'cmp' ? items[0] : { t: 'list', items };
    if (ei === 1 && items.length === 3) return { t: 'range', a: items[0], b: items[2] };
    if (ei === 2 && items.length === 4) return { t: 'range', a: items[0], a2: items[1], b: items[3] };
    throw new PErr('Ranges look like [1...10] or [1,3,...,11]');
  }
  function sub(tokens) { const r = parseTokens(tokens, userFns); if (!r) throw new PErr('Empty bound'); return r; }
  function primary() {
    need();
    const t = next();
    if (t.type === 'num') return { t: 'num', v: t.v, s: t.s };
    if (t.type === 'ddx') { const o = t.ord ? sub(t.ord) : null; return o ? { t: 'deriv', v: t.v, a: argChain(), ord: o } : { t: 'deriv', v: t.v, a: argChain() }; }
    if (t.type === 'lim') { if (!t.to.length) throw new PErr('Missing the value x approaches'); return { t: 'lim', v: t.v, to: sub(t.to), side: t.side, a: argChain() }; }
    if (t.type === 'int') {
      // body runs until "d<var>" at depth 0
      let d = 0, k = p;
      for (; k < T.length; k++) {
        const u = T[k];
        if (u.type === 'op') { if (['(', '[', '{', 'absL'].includes(u.v)) d++; else if (CLOSERS.has(u.v)) { if (!d) break; d--; } }
        if (!d && u.type === 'id' && u.v === 'd' && T[k + 1] && T[k + 1].type === 'id' && k > p) break;
      }
      if (!(T[k] && T[k].type === 'id' && T[k].v === 'd' && T[k + 1] && T[k + 1].type === 'id')) throw new PErr('Integrals need to end with dx (or dt, …)');
      const body = parseTokens(T.slice(p, k), userFns), v = T[k + 1].v;
      p = k + 2;
      return t.lo === null ? { t: 'integral', v, lo: null, hi: null, body } : { t: 'integral', v, lo: sub(t.lo), hi: sub(t.hi), body };
    }
    if (t.type === 'sum' || t.type === 'prod') {
      const lo = sub(t.lo);
      if (!(lo.t === 'cmp' && lo.ops.length === 1 && lo.ops[0] === '=' && lo.items[0].t === 'var')) throw new PErr(`The lower bound must look like n=1`);
      return { t: 'sum', prod: t.type === 'prod', v: lo.items[0].n, lo: lo.items[1], hi: sub(t.hi), body: argChain() };
    }
    if (t.type === 'op') {
      if (t.v === '(') {
        if (isOp(')')) throw new PErr('Empty parentheses');
        const L = args();
        return L.length > 1 ? { t: 'tuple', items: L } : { t: 'group', a: L[0] };
      }
      if (t.v === 'absL') { const save = absDepth; absDepth = 0; const a = sum(); absDepth = save; expect('absR'); return { t: 'abs', a }; }
      if (t.v === '|') { absDepth++; const a = sum(); absDepth--; expect('|'); return { t: 'abs', a }; }
      if (t.v === '[') { const save = absDepth; absDepth = 0; const l = listBody(']'); absDepth = save; if (l.t === 'cmp') throw new PErr('Unexpected comparison in list'); return l; }
      if (t.v === '{') {
        const save = absDepth; absDepth = 0; const cases = []; let dflt = null;
        if (isOp('}')) throw new PErr('Empty braces');
        for (;;) {
          const c = cmp();
          if (isOp(':')) { next(); if (c.t !== 'cmp') throw new PErr('Piecewise conditions must be comparisons'); cases.push({ c, v: sum() }); }
          else if (c.t === 'cmp') cases.push({ c, v: null });
          else { dflt = c; if (!isOp('}')) throw new PErr('The default value must come last'); }
          if (isOp(',')) { next(); continue; }
          expect('}'); break;
        }
        absDepth = save;
        return { t: 'pw', cases, def: dflt };
      }
      throw new PErr(`Unexpected '${t.v === 'absR' ? '|' : t.v}'`);
    }
    if (t.type === 'fn') {
      let pow = null;
      if (isOp('^')) { next(); pow = postfix(); }
      let A, paren = false;
      if (isOp('(')) { next(); paren = true; A = args(); }
      else A = [argChain()];
      let n = t.v;
      if (pow && pow.t === 'group' && pow.a.t === 'neg' && pow.a.a.t === 'num' && pow.a.a.v === 1 && INVERSE[n]) { n = INVERSE[n]; pow = null; }
      const f = FN[n];
      if (!f) throw new PErr(`'${n}' is not a function`);
      if (A.length < f.ar[0] || A.length > f.ar[1]) throw new PErr(f.ar[0] === f.ar[1] ? `'${n}' needs ${f.ar[0]} argument${f.ar[0] > 1 ? 's' : ''}` : `Wrong number of arguments for '${n}'`);
      if (t.base) { if (n !== 'log') throw new PErr('Only log takes a base'); return wrapPow({ t: 'fn', n: 'logbase', args: [A[0], sub(t.base)], paren }, pow); }
      if (XF[n]) {
        const bv = [];
        A = A.map((a, i) => {
          if (!XF[n].includes(i)) return a;
          if (a.t === 'var' && userFns.has(a.n)) return { t: 'fref', n: a.n };
          const fv = freeVars(a).vars; bv[i] = XV[n].find(c => fv.has(c)) || XV[n][0];
          if (a.t === 'var' && a.n === bv[i] && n !== 'laplace') { const sd = XV[n][0] === 's'; throw new PErr(sd ? `Give ${n} a transfer function: define H(s)=…, then ${n}(H)` : `Give ${n} a signal: define x(t)=…, then ${n}(x, ${n === 'ifourier' ? 't' : n === 'laplace' ? 's' : n === 'conv' ? 'h, t' : 'ω'})`); }
          return a;
        });
        return wrapPow({ t: 'fn', n, args: A, paren, bv }, pow);
      }
      return wrapPow({ t: 'fn', n, args: A, paren }, pow);
    }
    // identifier
    if (t.v === 'pdf' || t.v === 'cdf') throw new PErr(`Use ${t.v} as a method, like normaldist().${t.v}(x)`);
    if (userFns.has(t.v) && isOp('^') && !t.primes) {
      const save = p; next();
      if (isOp('(') && T[p + 1] && T[p + 1].type === 'op' && T[p + 1].v === '(') {
        next(); next(); const o = sum();
        if (isOp(')') && T[p + 1] && T[p + 1].v === ')' && T[p + 2] && T[p + 2].v === '(') { next(); next(); next(); return { t: 'call', n: t.v, args: args(), primes: 0, ord: o }; }
      }
      p = save;
    }
    if (userFns.has(t.v) && isOp('(')) { next(); return { t: 'call', n: t.v, args: args(), primes: t.primes || 0 }; }
    if (FN[t.v] && GREEK.includes(t.v) && !(userFns.greekVars && userFns.greekVars.has(t.v)) && !t.primes && isOp('(')) { next(); return { t: 'fn', n: t.v, args: args(), paren: true }; }
    if (t.v === 'u' && userFns.stepU && !t.primes && isOp('(')) {
      const save = p; next(); const A = args();
      if (userFns.stepU === 3 && !(A.length === 1 && ['t', 'n', 'k', 'tau'].some(c => freeVars(A[0]).vars.has(c)) && !freeVars(A[0]).vars.has('v'))) { p = save; return { t: 'var', n: 'u' }; } if (A.length !== 1) throw new PErr('u(t) is the unit step: it takes 1 argument'); return { t: 'fn', n: 'step', args: A, paren: true }; }
    if (t.primes) throw new PErr(`'${t.v}' isn’t a function, so it can’t have a prime`);
    return { t: 'var', n: t.v };
  }
  const wrapPow = (n, pow) => pow ? { t: 'bin', op: '^', a: n, b: pow } : n;
  if (!T.length) return null;
  const r = cmp();
  if (p < T.length) { const t = T[p]; throw new PErr(t.type === 'op' ? `Unexpected '${t.v === 'absR' ? '|' : t.v}'` : 'Unexpected input'); }
  return r;
}
function liftLim(n) { // MathQuill puts "lim f(x)" in a numerator when typing lim … / …; move the limit outside the fraction
  if (!n || typeof n !== 'object') return n;
  for (const k of ['a', 'b', 'body', 'lo', 'hi', 'to', 'def', 'i']) if (n[k] && typeof n[k] === 'object') n[k] = liftLim(n[k]);
  if (n.args) n.args = n.args.map(liftLim); if (n.items) n.items = n.items.map(liftLim);
  if (n.cases) n.cases = n.cases.map(c => ({ c: liftLim(c.c), v: c.v ? liftLim(c.v) : null }));
  if (n.t === 'bin' && (n.op === '/' || n.op === '*')) { const L = n.a.t === 'group' ? n.a.a : n.a; if ((L.t === 'lim' || L.t === 'sum') && !L.lifted) return { ...L, lifted: true, [L.t === 'lim' ? 'a' : 'body']: { t: 'bin', op: n.op, a: L.t === 'lim' ? L.a : L.body, b: n.b } }; }
  return n;
}
function parse(latex, userFns = new Set()) { return liftLim(parseTokens(lex(latex), userFns)); }

/* ======================= AST utilities ======================= */
function children(n) {
  const c = [];
  for (const k of ['a', 'a2', 'b', 'i', 'lo', 'hi', 'body', 'def', 'to', 'ord']) if (n[k] && typeof n[k] === 'object') c.push(n[k]);
  if (n.args) c.push(...n.args); if (n.items) c.push(...n.items);
  if (n.cases) for (const k of n.cases) { c.push(k.c); if (k.v) c.push(k.v); }
  return c;
}
function freeVars(n, bound = new Set(), out = { vars: new Set(), calls: new Set() }) {
  if (!n) return out;
  if (n.t === 'var') { if (!bound.has(n.n)) out.vars.add(n.n); return out; }
  if (n.t === 'call') { out.calls.add(n.n); }
  if (n.t === 'fref') { out.calls.add(n.n); return out; }
  if (n.t === 'fn' && XF[n.n]) {
    n.args.forEach((a, i) => { if (XF[n.n].includes(i) && a.t !== 'fref') { const b2 = new Set(bound); b2.add(xfVar(n, i)); freeVars(a, b2, out); } else freeVars(a, bound, out); });
    return out;
  }
  if ((n.t === 'sum' || n.t === 'integral') && n.lo !== null) {
    freeVars(n.lo, bound, out); freeVars(n.hi, bound, out);
    const b2 = new Set(bound); b2.add(n.v); freeVars(n.body, b2, out); return out;
  }
  if (n.t === 'integral') { freeVars(n.body, bound, out); return out; }
  if (n.t === 'lim') { freeVars(n.to, bound, out); const b2 = new Set(bound); b2.add(n.v); freeVars(n.a, b2, out); return out; }
  if (n.t === 'bin' && n.op === '^' && isT(n.b)) { freeVars(n.a, bound, out); return out; }
  if (n.t === 'call' && n.ord) freeVars(n.ord, bound, out);
  if (n.t === 'deriv') { if (!bound.has(n.v)) out.vars.add(n.v); }
  for (const c of children(n)) freeVars(c, bound, out);
  return out;
}
const isT = b => (b.t === 'var' && b.n === 'T') || (b.t === 'group' && b.a.t === 'var' && b.a.n === 'T');
function hasVar(n, v) { return freeVars(n).vars.has(v) || [...freeVars(n).calls].some(c => DEFS[c] && freeVars(DEFS[c].body, new Set(DEFS[c].params)).vars.has(v)); }
function clone(n) { return JSON.parse(JSON.stringify(n)); }
function subst(n, map) { // map: name -> AST
  if (!n || typeof n !== 'object') return n;
  if (n.t === 'var') return map.has(n.n) ? clone(map.get(n.n)) : n;
  const o = { ...n };
  if (n.t === 'lim') { o.to = subst(n.to, map); const m2 = new Map(map); m2.delete(n.v); o.a = subst(n.a, m2); return o; }
  if ((n.t === 'sum' || n.t === 'integral') && n.lo !== null) {
    o.lo = subst(n.lo, map); o.hi = subst(n.hi, map);
    const m2 = new Map(map); m2.delete(n.v); o.body = subst(n.body, m2); return o;
  }
  for (const k of ['a', 'a2', 'b', 'i', 'def', 'body', 'ord']) if (n[k]) o[k] = subst(n[k], map);
  if (n.args) o.args = n.args.map(x => subst(x, map));
  if (n.items) o.items = n.items.map(x => subst(x, map));
  if (n.cases) o.cases = n.cases.map(k => ({ c: subst(k.c, map), v: k.v ? subst(k.v, map) : null }));
  return o;
}

/* ======================= symbolic differentiation ======================= */
const N = v => ({ t: 'num', v, s: String(v) });
const isN = (n, v) => n.t === 'num' && (v === undefined || n.v === v);
const ad = (a, b) => isN(a, 0) ? b : isN(b, 0) ? a : (isN(a) && isN(b)) ? N(a.v + b.v) : { t: 'bin', op: '+', a, b };
const sb = (a, b) => isN(b, 0) ? a : isN(a, 0) ? ng(b) : (isN(a) && isN(b)) ? N(a.v - b.v) : { t: 'bin', op: '-', a, b };
const ml = (a, b) => (isN(a, 0) || isN(b, 0)) ? N(0) : isN(a, 1) ? b : isN(b, 1) ? a : (isN(a) && isN(b)) ? N(a.v * b.v) : { t: 'bin', op: '*', a, b };
const dv = (a, b) => isN(a, 0) ? N(0) : isN(b, 1) ? a : { t: 'bin', op: '/', a, b };
const pwN = (a, b) => isN(b, 0) ? N(1) : isN(b, 1) ? a : { t: 'bin', op: '^', a, b };
const ng = a => isN(a) ? N(-a.v) : a.t === 'neg' ? a.a : { t: 'neg', a };
const fn = (n, ...args) => ({ t: 'fn', n, args, paren: true });
const K = { t: 'angk' };
const DRULE = {
  sin: u => ml(K, fn('cos', u)), cos: u => ng(ml(K, fn('sin', u))), tan: u => ml(K, pwN(fn('sec', u), N(2))),
  sec: u => ml(K, ml(fn('sec', u), fn('tan', u))), csc: u => ng(ml(K, ml(fn('csc', u), fn('cot', u)))), cot: u => ng(ml(K, pwN(fn('csc', u), N(2)))),
  arcsin: u => dv(N(1), ml(K, fn('sqrt', sb(N(1), pwN(u, N(2)))))), arccos: u => ng(dv(N(1), ml(K, fn('sqrt', sb(N(1), pwN(u, N(2))))))),
  arctan: u => dv(N(1), ml(K, ad(N(1), pwN(u, N(2))))), arccot: u => ng(dv(N(1), ml(K, ad(N(1), pwN(u, N(2)))))),
  arcsec: u => dv(N(1), ml(K, ml(fn('abs', u), fn('sqrt', sb(pwN(u, N(2)), N(1)))))), arccsc: u => ng(dv(N(1), ml(K, ml(fn('abs', u), fn('sqrt', sb(pwN(u, N(2)), N(1))))))),
  sinh: u => fn('cosh', u), cosh: u => fn('sinh', u), tanh: u => pwN(fn('sech', u), N(2)),
  sech: u => ng(ml(fn('sech', u), fn('tanh', u))), csch: u => ng(ml(fn('csch', u), fn('coth', u))), coth: u => ng(pwN(fn('csch', u), N(2))),
  arcsinh: u => dv(N(1), fn('sqrt', ad(pwN(u, N(2)), N(1)))), arccosh: u => dv(N(1), fn('sqrt', sb(pwN(u, N(2)), N(1)))), arctanh: u => dv(N(1), sb(N(1), pwN(u, N(2)))),
  sqrt: u => dv(N(1), ml(N(2), fn('sqrt', u))), cbrt: u => dv(N(1), ml(N(3), pwN(fn('cbrt', u), N(2)))),
  ln: u => dv(N(1), u), log: u => dv(N(1), ml(u, fn('ln', N(10)))), exp: u => fn('exp', u),
  abs: u => fn('sign', u), sign: () => N(0), sgn: () => N(0), floor: () => N(0), ceil: () => N(0), round: () => N(0),
  erf: u => ml(dv(N(2), fn('sqrt', { t: 'var', n: 'pi' })), fn('exp', ng(pwN(u, N(2))))),
};
DRULE.arsinh = DRULE.arcsinh; DRULE.arcosh = DRULE.arccosh; DRULE.artanh = DRULE.arctanh;
function D(n, v, depth = 0) {
  if (depth > 40) return { t: 'nd', v, a: n };
  const d = x => D(x, v, depth + 1);
  switch (n.t) {
    case 'num': return N(0);
    case 'var': return N(n.n === v ? 1 : 0);
    case 'angk': return N(0);
    case 'group': return d(n.a);
    case 'neg': return ng(d(n.a));
    case 'abs': return ml(fn('sign', n.a), d(n.a));
    case 'bin': {
      const a = n.a, b = n.b;
      if (n.op === '+') return ad(d(a), d(b));
      if (n.op === '-') return sb(d(a), d(b));
      if (n.op === '*') return ad(ml(d(a), b), ml(a, d(b)));
      if (n.op === '/') return dv(sb(ml(d(a), b), ml(a, d(b))), pwN(b, N(2)));
      if (n.op === '^') {
        const bv = hasVar(b, v), av = hasVar(a, v);
        if (!bv) return ml(ml(b, pwN(a, isN(b) ? N(b.v - 1) : sb(b, N(1)))), d(a));
        if (!av) return ml(ml(n, fn('ln', a)), d(b));
        return ml(n, ad(ml(d(b), fn('ln', a)), dv(ml(b, d(a)), a)));
      }
      break;
    }
    case 'fn': {
      if (n.args.length === 1 && DRULE[n.n]) return ml(DRULE[n.n](n.args[0]), d(n.args[0]));
      if (n.n === 'nthroot' && !hasVar(n.args[1], v)) return d(pwN(n.args[0], dv(N(1), n.args[1])));
      if (n.n === 'logbase' && !hasVar(n.args[1], v)) return dv(d(fn('ln', n.args[0])), fn('ln', n.args[1]));
      if (!n.args.some(a => hasVar(a, v))) return N(0);
      return { t: 'nd', v, a: n };
    }
    case 'call': {
      const def = DEFS[n.n];
      if (!def || def.params.length !== n.args.length) return { t: 'nd', v, a: n };
      if (!n.args.some(a => hasVar(a, v))) return N(0);
      let body = n.primes ? derivBody(n.n, n.primes) : def.body;
      if (!body) return { t: 'nd', v, a: n };
      return d(subst(body, new Map(def.params.map((p, i) => [p, { t: 'group', a: n.args[i] }]))));
    }
    case 'pw': return { t: 'pw', cases: n.cases.map(k => ({ c: k.c, v: k.v ? d(k.v) : N(0) })), def: n.def ? d(n.def) : null };
    case 'list': return { t: 'list', items: n.items.map(d) };
    case 'tuple': return { t: 'tuple', items: n.items.map(d) };
    case 'deriv': if (n.ord) break; return d(D(n.a, n.v, depth + 1));
    case 'sum': if (n.v !== v && !hasVar(n.lo, v) && !hasVar(n.hi, v)) return { ...n, body: d(n.body) }; break;
    case 'integral': {
      if (n.lo === null) { if (n.v === v) return n.body; break; }
      if (n.v === v || !hasVar(n.body, v)) {
        const at = x => subst(n.body, new Map([[n.v, { t: 'group', a: x }]]));
        return sb(ml(at(n.hi), d(n.hi)), ml(at(n.lo), d(n.lo)));
      }
      break;
    }
    case 'fact': case 'index': case 'member': case 'method': case 'range': case 'nd': break;
  }
  if (!hasVar(n, v)) return N(0);
  return { t: 'nd', v, a: n };
}
function Ds(a, v) { const d = D(a, v); if (E.cas) { try { const r = E.cas.simplify(d); if (r) return r; } catch (e) { } } return d; }
function derivBody(name, k) {
  const def = DEFS[name]; if (!def) return null;
  def.dcache = def.dcache || [def.body];
  for (let i = def.dcache.length; i <= k; i++) def.dcache[i] = Ds(def.dcache[i - 1], def.params[0]);
  return def.dcache[k];
}

/* ======================= compiler ======================= */
const GL_X = [-0.9739065285171717, -0.8650633666889845, -0.6794095682990244, -0.4333953941292472, -0.1488743389816312, 0.1488743389816312, 0.4333953941292472, 0.6794095682990244, 0.8650633666889845, 0.9739065285171717];
const GL_W = [0.0666713443086881, 0.1494513491505806, 0.2190863625159820, 0.2692667193099963, 0.2955242247147529, 0.2955242247147529, 0.2692667193099963, 0.2190863625159820, 0.1494513491505806, 0.0666713443086881];
function integrate(f, a, b) {
  if (a === b) return 0;
  if (a > b) return -integrate(f, b, a);
  if (!isFinite(a) || !isFinite(b)) {
    if (a === -Infinity && b === Infinity) return integrate(f, -Infinity, 0) + integrate(f, 0, Infinity);
    const s = Math.max(1, Math.abs(isFinite(a) ? a : b));
    if (b === Infinity) return tanhSinh(t => { const x = a + s * t / (1 - t); return f(x) * s / ((1 - t) ** 2); }, 0, 1);
    if (a === -Infinity) return tanhSinh(t => { const x = b - s * t / (1 - t); return f(x) * s / ((1 - t) ** 2); }, 0, 1);
    return NaN;
  }
  return tanhSinh(f, a, b);
}
// double-exponential (tanh-sinh) quadrature: robust to endpoint singularities such as ln x or 1/sqrt(x) at 0
function tanhSinh(f, a, b) {
  const c = (a + b) / 2, d = (b - a) / 2, HP = Math.PI / 2;
  const level = h => {
    let s = 0;
    for (let t = -3.2; t <= 3.2 + 1e-12; t += h) {
      const u = HP * Math.sinh(t), ch = Math.cosh(u), x = Math.tanh(u), w = HP * Math.cosh(t) / (ch * ch);
      if (w < 1e-300) continue;
      const xx = c + d * x; if (xx <= a || xx >= b) continue;
      const v = f(xx); if (typeof v === 'number' && isFinite(v)) s += w * v;
    }
    return s * h * d;
  };
  let prev = level(1 / 8), cur = level(1 / 16);
  if (Math.abs(cur - prev) > 1e-11 * Math.max(1, Math.abs(cur))) { prev = cur; cur = level(1 / 32); if (Math.abs(cur - prev) > 1e-11 * Math.max(1, Math.abs(cur))) cur = level(1 / 64); }
  return cur;
}
function gl(f, a, b, m) {
  const h = (b - a) / m; let s = 0;
  for (let k = 0; k < m; k++) { const c = a + (k + 0.5) * h; for (let j = 0; j < 10; j++) { const v = f(c + 0.5 * h * GL_X[j]); s += GL_W[j] * v; } }
  return s * h / 2;
}
const mkCtx = () => ({ P: new Map(), n: 0 });
const bind = (ctx, v) => { const c = { P: new Map(ctx.P), n: ctx.n + 1 }; c.P.set(v, ctx.n); return [c, ctx.n]; };
// Sub-expressions that depend on nothing but constants and defined variables are evaluated once
// per analysis (variables only change on re-analysis), e.g. [1...50], f^{(3)}(0), ∫_0^1 g dt.
const FOLD_T = new Set(['bin', 'fn', 'call', 'range', 'list', 'sum', 'integral', 'lim', 'abs', 'fact', 'neg', 'group', 'index', 'tuple', 'method', 'member']);
const constCache = new WeakMap();
function nodeSize(n, cap = 4) { let k = 0; const w = m => { if (!m || typeof m !== 'object' || k > cap) return; k++; children(m).forEach(w); }; w(n); return k; }
function isConstNode(n, ctx) {
  let c = constCache.get(n);
  if (c === undefined) { const fv = freeVars(n); c = [...fv.vars].filter(v => !CONSTS.has(v)); c = c.some(v => RESERVED.has(v)) ? null : c; constCache.set(n, c); }
  return c !== null && !c.some(v => ctx.P.has(v));
}
function compile(n, ctx = mkCtx()) {
  if (FOLD_T.has(n.t) && n.t !== 'group' && (n.t === 'range' || n.t === 'sum' || n.t === 'integral' || n.t === 'call' || nodeSize(n) > 3) && isConstNode(n, ctx) && !hasRandom(n)) {
    const f = compileRaw(n, ctx); let done = false, v;
    return (S, A) => { if (!done) { v = f(S, A); done = true; } return v; };
  }
  return compileRaw(n, ctx);
}
function hasRandom(n) { let r = false; const w = m => { if (!m || typeof m !== 'object' || r) return; if (m.t === 'fn' && (m.n === 'random' || m.n === 'shuffle')) r = true; children(m).forEach(w); }; w(n); return r; }
function compileRaw(n, ctx = mkCtx()) {
  switch (n.t) {
    case 'num': { const v = n.v; return () => v; }
    case 'angk': return () => E.ANG;
    case 'var': {
      const nm = n.n;
      if (ctx.P.has(nm)) { const i = ctx.P.get(nm); return (S, A) => A[i]; }
      switch (nm) {
        case 'x': return S => S.x; case 'y': return S => S.y; case 't': return S => S.t; case 'theta': return S => S.theta; case 'r': return S => S.r;
        case 'u': if (E.mode === '3d') return S => S.u; break; case 'v': if (E.mode === '3d') return S => S.v; break;
        case 'rho': if (E.mode === '3d') return S => S.rho; break; case 'phi': if (E.mode === '3d') return S => S.phi; break;
        case 'z': return S => { const v = G.z; return v !== undefined ? v : S.z; };
        case 'i': return () => { const v = G.i; return v !== undefined ? v : E.complex ? I : NaN; };
        case 'j': if (CONSTS.has('j')) return () => I; break;
        case 'pi': return () => Math.PI; case 'e': return () => Math.E; case 'tau': return () => 2 * Math.PI;
      }
      return () => { const v = G[nm]; return v === undefined ? NaN : v; };
    }
    case 'group': return compile(n.a, ctx);
    case 'neg': { const a = compile(n.a, ctx); return (S, A) => { const v = a(S, A); return typeof v === 'number' ? -v : bc1g(NEG, v); }; }
    case 'abs': { const a = compile(n.a, ctx); return (S, A) => { const v = a(S, A); return typeof v === 'number' ? Math.abs(v) : bc1g(x => isC(x) ? cabs(x) : isM(x) ? mdet(x) : num(x) ? Math.abs(x) : NaN, v); }; }
    case 'fact': { const a = compile(n.a, ctx); return (S, A) => bc1(v => gamma(v + 1), a(S, A)); }
    case 'bin': {
      const a = compile(n.a, ctx), b = compile(n.b, ctx);
      switch (n.op) {
        case '+': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x + y : bc2(ADD, x, y); };
        case '-': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x - y : bc2(SUB, x, y); };
        case '*':
          if (n.cross) return (S, A) => { const x = a(S, A), y = b(S, A); if (typeof x === 'number' && typeof y === 'number') return x * y; const isV = q => q instanceof Pt || q instanceof Vec; return isV(x) && isV(y) ? FN.cross.f(x, y) : bc2(MUL, x, y); }; // a × b
          return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x * y : bc2(MUL, x, y); };
        case '/': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x / y : bc2(DIV, x, y); };
        case '^':
          if (isT(n.b)) return (S, A) => { const x = a(S, A); if (isM(x) && G.T === undefined) return FN.transpose.f(x); return bc2(POW, x, b(S, A)); };
          if (n.b.t === 'num' && n.b.v === 2) return (S, A) => { const x = a(S, A); return typeof x === 'number' ? x * x : bc2(POW, x, 2); };
          return (S, A) => { const x = a(S, A), y = b(S, A); if (typeof x === 'number' && typeof y === 'number') { const r = pw(x, y); return (r !== r && E.complex && isFinite(x) && isFinite(y)) ? cpow(x, y) : r; } return bc2(POW, x, y); };
      }
      break;
    }
    case 'fref': throw new PErr(`Use ${n.n}(…) with an argument here`);
    case 'fn': {
      if (XFH[n.n]) return XFH[n.n](n, ctx);
      const F = FN[n.n], as = n.args.map(c => compile(c, ctx));
      if (F.kind === 's') {
        const f = F.f, cf = CF[n.n];
        const g1 = v => { if (typeof v === 'number') { const r = f(v); return (cf && E.complex && Number.isNaN(r) && isFinite(v)) ? cf(v) : r; } if (isC(v)) return cf ? cf(v) : NaN; if (isM(v) && n.n === 'exp') return NaN; return NaN; };
        const gN = (...xs) => { if (xs.every(num)) { const r = f(...xs); return (cf && E.complex && Number.isNaN(r) && xs.every(isFinite)) ? cf(...xs) : r; } return cf && xs.every(sc) ? cf(...xs) : NaN; };
        if (as.length === 1) { const a0 = as[0]; return (S, A) => { const v = a0(S, A); if (typeof v === 'number') { const r = f(v); return (cf && E.complex && r !== r && v === v && isFinite(v)) ? cf(v) : r; } return isArr(v) ? bc1g(g1, v) : g1(v); }; }
        return (S, A) => bcN(gN, as.map(c => c(S, A)));
      }
      const f = F.f; return (S, A) => f(...as.map(c => c(S, A)));
    }
    case 'call': {
      const as = n.args.map(c => compile(c, ctx));
      if (n.ord) {
        const of = compile(n.ord, ctx), nm = n.n, byOrd = [];
        return (S, A) => {
          const k = of(S, A); if (!num(k) || k < 0 || k > 60) return NaN; const kk = Math.round(k);
          if (as.length === 1) { // f^{(k)}(a) at a constant point (Taylor sums) is looked up, not recomputed
            const x = as[0](S, A);
            if (typeof x === 'number') { let m = byOrd[kk]; if (!m) m = byOrd[kk] = new Map(); let v = m.get(x); if (v === undefined) { const key = nm + "'".repeat(kk); if (!UF[key]) { if (!DEFS[nm]) return NaN; try { UF[key] = mkUF(derivBody(nm, kk), DEFS[nm].params); } catch (e) { return NaN; } } v = UF[key](S, [x]); if (m.size > 20000) m.clear(); m.set(x, v); } return v; }
          }
          const key = nm + "'".repeat(kk);
          if (!UF[key]) { if (!DEFS[nm]) return NaN; try { UF[key] = mkUF(derivBody(nm, kk), DEFS[nm].params); } catch (e) { return NaN; } }
          return UF[key](S, as.map(c => c(S, A)));
        };
      }
      const key = n.n + "'".repeat(n.primes || 0);
      return (S, A) => { const f = UF[key]; if (!f) return NaN; return f(S, as.map(c => c(S, A))); };
    }
    case 'lim': {
      const to = compile(n.to, ctx), [c2, idx] = bind(ctx, n.v), body = compile(n.a, c2), side = n.side;
      return (S, A) => {
        const a = to(S, A); if (!num(a)) return NaN; const A2 = A ? A.slice() : [];
        return limit(t => { A2[idx] = t; return body(S, A2); }, a, side);
      };
    }
    case 'pw': {
      const cs = n.cases.map(k => ({ c: compileCmp(k.c, ctx), v: k.v ? compile(k.v, ctx) : null })), d = n.def ? compile(n.def, ctx) : null;
      return (S, A) => {
        for (let i = 0; i < cs.length; i++) {
          const cv = cs[i].c(S, A);
          if (typeof cv === 'boolean') { if (cv) return cs[i].v ? cs[i].v(S, A) : 1; continue; }
          // list condition: evaluate the rest elementwise
          const conds = [cv, ...cs.slice(i + 1).map(k => k.c(S, A))], vals = cs.slice(i).map(k => k.v ? k.v(S, A) : 1), dv = d ? d(S, A) : NaN;
          const pick = (...xs) => { const m = conds.length; for (let j = 0; j < m; j++) if (xs[j]) return xs[m + j]; return xs[2 * m]; };
          return bcN(pick, [...conds, ...vals, dv]);
        }
        return d ? d(S, A) : NaN;
      };
    }
    case 'cmp': throw new PErr('Comparisons can only be used inside { } or list filters');
    case 'tuple': {
      if (n.items.length !== 2 && n.items.length !== 3) throw new PErr('Points need two or three coordinates');
      const fx = compile(n.items[0], ctx), fy = compile(n.items[1], ctx);
      if (n.items.length === 3) { const fz = compile(n.items[2], ctx); return (S, A) => bcN((p, q, r) => (num(p) && num(q) && num(r)) ? new Pt(p, q, r) : NaN, [fx(S, A), fy(S, A), fz(S, A)]); }
      return (S, A) => { const x = fx(S, A), y = fy(S, A); return typeof x === 'number' && typeof y === 'number' ? new Pt(x, y) : bc2((p, q) => (num(p) && num(q)) ? new Pt(p, q) : NaN, x, y); };
    }
    case 'list': {
      if (n.items.length && n.items.every(it => it.t === 'list')) {
        const rows = n.items.map(r => r.items.map(c => compile(c, ctx)));
        if (new Set(rows.map(r => r.length)).size !== 1) throw new PErr('Every row of a matrix needs the same length');
        return (S, A) => new Mat(rows.map(r => r.map(f => { const v = f(S, A); return sc(v) ? v : NaN; })));
      }
      const its = n.items.map(c => c.t === 'cmp' ? compileCmp(c, ctx) : compile(c, ctx));
      return (S, A) => { const out = []; for (const f of its) { const v = f(S, A); if (isArr(v)) out.push(...v); else out.push(v); } return out; };
    }
    case 'range': {
      const a = compile(n.a, ctx), b = compile(n.b, ctx), a2 = n.a2 ? compile(n.a2, ctx) : null;
      return (S, A) => {
        const s = a(S, A), e = b(S, A); let st = a2 ? a2(S, A) - s : (e >= s ? 1 : -1);
        if (!num(s) || !num(e) || !num(st) || !isFinite(s) || !isFinite(e) || st === 0) return [];
        const out = []; const cnt = Math.floor((e - s) / st + 1e-9);
        if (cnt < 0 || cnt > 10000) return out;
        for (let k = 0; k <= cnt; k++) out.push(+(s + k * st).toPrecision(15));
        return out;
      };
    }
    case 'index': {
      const a = compile(n.a, ctx), ic = n.i.t === 'cmp' ? compileCmp(n.i, ctx) : compile(n.i, ctx);
      const at = (L, k) => { const j = Math.round(k) - 1; return j >= 0 && j < L.length ? L[j] : NaN; };
      return (S, A) => {
        const L = a(S, A), i = ic(S, A); if (!isArr(L)) return NaN;
        if (isArr(i)) { if (typeof i[0] === 'boolean' || i.length === 0) return L.filter((_, k) => i[k] === true); return i.map(k => at(L, k)); }
        if (typeof i === 'boolean') return i ? L : [];
        return at(L, i);
      };
    }
    case 'member': {
      const a = compile(n.a, ctx), m = n.m;
      if (m !== 'x' && m !== 'y') throw new PErr(`Points only have .x and .y`);
      return (S, A) => { const v = a(S, A); const g = p => p instanceof Pt ? p[m] : NaN; return isArr(v) ? v.map(g) : g(v); };
    }
    case 'method': {
      const a = compile(n.a, ctx), as = n.args.map(c => compile(c, ctx)), m = n.m;
      return (S, A) => distMethod(a(S, A), m, as.map(c => c(S, A)));
    }
    case 'deriv': {
      if (!n.ord) return compile(Ds(n.a, n.v), ctx);
      const of = compile(n.ord, ctx), asts = [n.a], fns = new Map();
      return (S, A) => {
        const k = of(S, A); if (!num(k) || k < 0 || k > 60) return NaN; const kk = Math.round(k);
        let f = fns.get(kk);
        if (!f) { for (let j = asts.length; j <= kk; j++) asts[j] = Ds(asts[j - 1], n.v); f = compile(asts[kk], ctx); fns.set(kk, f); }
        return f(S, A);
      };
    }
    case 'nd': {
      const v = n.v, fa = compile(n.a, ctx);
      const ev = (S, A, val) => {
        if (ctx.P.has(v)) { const A2 = A.slice(); A2[ctx.P.get(v)] = val; return fa(S, A2); }
        if (RESERVED.has(v)) { const old = S[v]; S[v] = val; const r = fa(S, A); S[v] = old; return r; }
        return NaN;
      };
      return (S, A) => {
        const x0 = ctx.P.has(v) ? A[ctx.P.get(v)] : S[v];
        if (!num(x0)) return NaN;
        const h = 1e-5 * Math.max(1, Math.abs(x0));
        const f1 = ev(S, A, x0 + h), f2 = ev(S, A, x0 - h);
        return bc2((p, q) => (p - q) / (2 * h), f1, f2);
      };
    }
    case 'integral': {
      if (n.lo === null) {
        let anti = null; if (E.cas) { try { anti = E.cas.integrate(n.body, n.v); } catch (e) { } }
        if (anti) return compile(anti, ctx);
        return compile({ t: 'integral', v: '__t', lo: N(0), hi: { t: 'var', n: n.v }, body: subst(n.body, new Map([[n.v, { t: 'var', n: '__t' }]])) }, ctx);
      }
      const lo = compile(n.lo, ctx), hi = compile(n.hi, ctx), [c2, idx] = bind(ctx, n.v), body = compile(n.body, c2);
      // integrand that depends only on its own variable and constants: neighbouring upper limits (a curve
      // y = ∫_a^x g dt sampled left to right) reuse the last value plus a short Gauss–Legendre step
      const simple = [...freeVars(n.body).vars].every(v => v === n.v || CONSTS.has(v) || (!RESERVED.has(v) && !ctx.P.has(v)));
      let pl = NaN, ph = NaN, pv = NaN;
      return (S, A) => {
        const L = lo(S, A), H = hi(S, A), A2 = A ? A.slice() : [];
        const g = t => { A2[idx] = t; const v = body(S, A2); return typeof v === 'number' ? v : NaN; };
        return bc2((l, h) => {
          if (simple && num(l) && num(h) && isFinite(l) && isFinite(h)) {
            if (l === pl && Number.isFinite(pv) && Math.abs(h - ph) <= 0.05 * Math.max(1e-6, Math.abs(h - l)) && Math.abs(h - ph) < 0.25) {
              const inc = gl(g, ph, h, 1);
              if (Number.isFinite(inc)) { pv += inc; ph = h; return pv; }
            }
            const v = integrate(g, l, h); pl = l; ph = h; pv = v; return v;
          }
          return integrate(g, l, h);
        }, L, H);
      };
    }
    case 'sum': {
      const lo = compile(n.lo, ctx), hi = compile(n.hi, ctx), [c2, idx] = bind(ctx, n.v), body = compile(n.body, c2), prod = n.prod;
      return (S, A) => {
        const L = lo(S, A), H = hi(S, A), A2 = A ? A.slice() : [];
        return bc2((l, h) => {
          l = Math.round(l);
          if (h === Infinity && isFinite(l)) {
            const term = k => { A2[idx] = k; return body(S, A2); };
            // complex terms: sum the real and imaginary parts separately (products via logs)
            let cx = false; for (let k = l; k < l + 4; k++) { const v = term(k); if (isC(v)) { cx = true; break; } }
            if (!cx) return infSum(k => { const v = term(k); return num(v) ? v : NaN; }, l, prod);
            if (prod) { const lg = k => { const v = term(k); return sc(v) ? CF.ln(v) : NaN; }; const re = infSum(k => toC(lg(k)).re, l, false), im = infSum(k => toC(lg(k)).im, l, false); return cexp(C(re, im)); }
            const re = infSum(k => { const v = term(k); return sc(v) ? toC(v).re : NaN; }, l, false), im = infSum(k => { const v = term(k); return sc(v) ? toC(v).im : NaN; }, l, false);
            return C(re, im);
          }
          h = Math.round(h); if (!isFinite(l) || !isFinite(h)) return NaN;
          if (h - l > 1e6) return NaN;
          let s = null;
          for (let k = l; k <= h; k++) {
            A2[idx] = k; const v = body(S, A2);
            if (s === null) s = v;
            else if (typeof v === 'number' && typeof s === 'number') { if (prod) s *= v; else s += v; }
            else s = bc2(prod ? MUL : ADD, s, v); // complex numbers, points, lists
          }
          return s === null ? (prod ? 1 : 0) : s;
        }, L, H);
      };
    }
    case 'ellipsis': throw new PErr('Unexpected ...');
  }
  throw new PErr('Unsupported expression');
}
function bc1g(f, a) { return isArr(a) ? a.map(v => bc1g(f, v)) : f(a); }

function compileCmp(n, ctx) {
  const fs = n.items.map(i => compile(i, ctx)), ops = n.ops;
  if (ops.includes('~')) throw new PErr('~ is only for regressions');
  return (S, A) => {
    let a = fs[0](S, A), res = true;
    for (let i = 0; i < ops.length; i++) {
      const b = fs[i + 1](S, A), o = ops[i];
      const r = (typeof a === 'number' && typeof b === 'number') ? cmpOp(o, a, b) : bc2((p, q) => cmpOp(o, p, q), a, b);
      res = res === true ? r : bc2((p, q) => p && q, res, r);
      a = b;
    }
    return res;
  };
}

/* ======================= limits & infinite series ======================= */
function richardson(vals, r) { // vals[k] ~ L + c*h_k with h_{k+1} = h_k / r
  let best = null, bestErr = Infinity; const R = [];
  for (let k = 0; k + 1 < vals.length; k++) R.push((r * vals[k + 1] - vals[k]) / (r - 1));
  for (let k = 0; k + 1 < R.length; k++) { const e = Math.abs(R[k + 1] - R[k]); if (isFinite(e) && e < bestErr) { bestErr = e; best = R[k + 1]; } }
  return { v: best, err: bestErr };
}
function seqLimit(f, xs, r) {
  const vals = xs.map(f).map(v => num(v) ? v : isC(v) ? v : NaN);
  if (vals.some(isC)) return NaN;
  const fin = vals.filter(v => isFinite(v));
  if (fin.length < 4) { const last = vals.slice(-3); if (last.every(v => v === Infinity)) return Infinity; if (last.every(v => v === -Infinity)) return -Infinity; return NaN; }
  const tail = vals.slice(-6).filter(isFinite);
  if (tail.length >= 4 && tail.every((v, i) => i === 0 || Math.abs(v) > Math.abs(tail[i - 1]) * 1.5) && Math.abs(tail[tail.length - 1]) > 1e6) return tail[tail.length - 1] > 0 ? Infinity : -Infinity;
  const ex = richardson(vals.filter(isFinite), r), last = fin[fin.length - 1];
  const scale = Math.max(1, Math.abs(last));
  if (Math.abs(fin[fin.length - 1] - fin[fin.length - 2]) < 1e-10 * scale) return snap(last);
  if (ex.v !== null && ex.err < 1e-6 * Math.max(1, Math.abs(ex.v))) return snap(ex.v);
  const spread = Math.max(...tail) - Math.min(...tail);
  if (spread < 1e-4 * scale) return snap(last);
  return NaN;
}
const snap = v => { const r = Math.round(v); if (Math.abs(v - r) < 1e-9 * Math.max(1, Math.abs(v))) return r; return v; };
function limit(f, a, side) {
  if (a === Infinity || a === -Infinity) { const sg = a > 0 ? 1 : -1, xs = []; for (let k = 1; k <= 9; k++) xs.push(sg * Math.pow(4, k * 1.5)); return seqLimit(f, xs, 8); }
  const one = s => { const xs = []; for (let k = 1; k <= 12; k++) xs.push(a + s * Math.pow(4, -k)); return seqLimit(f, xs, 4); };
  if (side > 0) return one(1); if (side < 0) return one(-1);
  const L = one(-1), R = one(1);
  if (L === R) return L;
  if (isFinite(L) && isFinite(R) && Math.abs(L - R) < 1e-6 * Math.max(1, Math.abs(L))) return snap((L + R) / 2);
  return NaN;
}
function infSum(term, lo, prod) {
  if (prod) { const s = infSum(k => { const t = term(k); return t > 0 ? Math.log(t) : NaN; }, lo, false); return isFinite(s) ? Math.exp(s) : s === -Infinity ? 0 : s; }
  let s = 0, k = lo, t = 0; const ps = [];
  const N = 2000;
  for (; k < lo + N; k++) {
    t = term(k); if (!num(t) || Number.isNaN(t)) return NaN; if (!isFinite(t)) return t;
    s += t; ps.push(s);
    if (k - lo > 20 && Math.abs(t) < 1e-17 * Math.max(1, Math.abs(s)) && Math.abs(term(k + 1)) < 1e-17 * Math.max(1, Math.abs(s))) return s;
  }
  // terms must go to zero
  const tN = term(k), t2N = term(2 * k), t4N = term(4 * k);
  const alt = ps.length > 10 && Math.sign(term(k)) !== Math.sign(term(k + 1));
  if (!alt && (Math.abs(t4N) > 1e-9 && Math.abs(t4N) >= Math.abs(tN) * 0.999)) return Math.sign(tN) > 0 ? Infinity : tN < 0 ? -Infinity : NaN;
  if (alt) { // repeated averaging of partial sums (Euler transform)
    let seq = ps.slice(-40);
    for (let r = 0; r < 30 && seq.length > 2; r++) seq = seq.slice(1).map((v, i) => (v + seq[i]) / 2);
    return snap(seq[seq.length - 1]);
  }
  // positive tail: decay rate p from t(N)/t(2N)
  const p = Math.log2(Math.abs(tN / t2N));
  if (!(p > 1.0005) && Math.abs(tN) > 1e-15) return tN > 0 ? Infinity : -Infinity;
  // Euler–Maclaurin tail: sum_{n>=k} f(n) ≈ ∫_k^∞ f + f(k)/2 - f'(k)/12
  const tail = gl(u => { const v = term(k / u); return num(v) ? v * k / (u * u) : 0; }, 1e-9, 1, 24), h = 1e-3 * k, dfk = (term(k + h) - term(k - h)) / (2 * h);
  if (!isFinite(tail)) return NaN;
  return s + tail + tN / 2 - dfk / 12;
}
E.limit = limit; E.infSum = infSum;

/* ======================= regression ======================= */
function solveLin(M, b) {
  const n = b.length, A = M.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r;
    if (Math.abs(A[p][c]) < 1e-300) return null;
    [A[c], A[p]] = [A[p], A[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = A[r][c] / A[c][c]; for (let k = c; k <= n; k++) A[r][k] -= f * A[c][k]; }
  }
  return A.map((r, i) => r[n] / r[i]);
}
function fitLM(resid, np) {
  const cost = r => r.reduce((s, v) => s + v * v, 0);
  let best = null;
  for (const init of [1, 0.5, -1, 0.1, 2]) {
    let p = new Array(np).fill(init), r = resid(p), c = cost(r), lam = 1e-3;
    if (!isFinite(c)) continue;
    for (let it = 0; it < 300; it++) {
      const J = [];
      for (let j = 0; j < np; j++) { const h = 1e-7 * Math.max(1, Math.abs(p[j])), q = p.slice(); q[j] += h; const r2 = resid(q); J.push(r2.map((v, k) => (v - r[k]) / h)); }
      const JTJ = [...Array(np)].map((_, i) => [...Array(np)].map((_, j) => J[i].reduce((s, v, k) => s + v * J[j][k], 0)));
      const g = J.map(col => col.reduce((s, v, k) => s + v * r[k], 0));
      let improved = false;
      for (let tries = 0; tries < 12; tries++) {
        const M = JTJ.map((row, i) => row.map((v, j) => v + (i === j ? lam * (v || 1) : 0)));
        const d = solveLin(M, g.map(v => -v));
        if (!d) { lam *= 10; continue; }
        const q = p.map((v, i) => v + d[i]), rq = resid(q), cq = cost(rq);
        if (isFinite(cq) && cq < c) { const rel = (c - cq) / Math.max(c, 1e-300); p = q; r = rq; c = cq; lam = Math.max(lam / 3, 1e-12); improved = true; if (rel < 1e-14) it = 1e9; break; }
        lam *= 4;
      }
      if (!improved) break;
    }
    if (!best || c < best.c) best = { p, c };
  }
  return best;
}

/* ======================= analysis ======================= */
const isNumLit = n => n.t === 'num' || (n.t === 'neg' && n.a.t === 'num');
const numLitVal = n => n.t === 'num' ? n.v : -n.a.v;
const flipOp = o => ({ '<': '>', '>': '<', '<=': '>=', '>=': '<=', '=': '=' }[o]);
const isV = (n, name) => n && n.t === 'var' && n.n === name;
const dispName = n => (n === 'theta' ? 'θ' : GREEK.includes(n) ? n : n.replace(/_(.*)$/, '₍$1₎').replace(/₍(.*)₎/, (m, s) => '_' + s));

function analyze(rows, opts = {}) {
  E.gen = (E.gen || 0) + 1;
  E.mode = opts.mode || '2d'; E.complex = opts.complex !== false;
  const userZ = rows.some(r => r.type === 'expr' && /^\s*z\s*=/.test(r.latex || '') && E.mode === '2d');
  RESERVED.clear(); ['x', 'y', 't', 'theta', 'r'].forEach(v => RESERVED.add(v));
  if (E.mode === '3d') ['z', 'u', 'v', 'rho', 'phi'].forEach(v => RESERVED.add(v));
  else if (E.complex && !userZ) RESERVED.add('z');
  CONSTS.delete('i'); if (E.complex) CONSTS.add('i');
  const userJ = rows.some(r => r.type === 'expr' && /^\s*j\s*=/.test(r.latex || ''));
  CONSTS.delete('j'); if (E.complex && !userJ) CONSTS.add('j');
  for (const k in G) delete G[k];
  for (const k in UF) delete UF[k];
  DEFS = Object.create(null);
  const results = new Map(), items = [];
  const exprRows = [];
  const R = id => results.get(id);
  // ---------- lex + find function names ----------
  const fnNames = new Set();
  for (const row of rows) {
    const res = { id: row.id, type: row.type }; results.set(row.id, res);
    if (row.type === 'note' || row.type === 'folder') continue;
    if (row.type === 'table') {
      res.cols = row.cols.map(c => { const o = {}; try { o.tokens = lex(c.latex || ''); } catch (e) { o.error = e.message; } return o; });
      continue;
    }
    exprRows.push(row);
    if (!row.latex || !row.latex.trim()) { res.empty = true; continue; }
    try {
      const T = lex(row.latex); res.tokens = T;
      if (T.length > 3 && T[0].type === 'id' && T[1].type === 'op' && T[1].v === '(') {
        let k = 2, ok = true;
        for (;;) { if (!(T[k] && T[k].type === 'id' && !T[k].primes)) { ok = false; break; } k++; if (T[k] && T[k].type === 'op' && T[k].v === ',') { k++; continue; } break; }
        const sigName = (T[0].v === 'x' || T[0].v === 'y') && k === 3 && SIG_PARAMS.has(T[2].v); // x(t), y(n): signals
        if (ok && T[k] && T[k].v === ')' && T[k + 1] && T[k + 1].type === 'op' && T[k + 1].v === '=' && (!RESERVED.has(T[0].v) || sigName) && !CONSTS.has(T[0].v) && !T[0].primes) fnNames.add(T[0].v);
      }
    } catch (e) { res.error = e.message; }
  }
  fnNames.stepU = (E.mode === '2d' ? 2 : 3) * (!fnNames.has('u') && !rows.some(r => r.type === 'expr' && /^\s*u\s*=/.test(r.latex || '')));
  fnNames.greekVars = new Set(); for (const r of rows) { const m = r.type === 'expr' && /^\s*\\(zeta|gamma|Gamma)\s*=/.exec(r.latex || ''); if (m) fnNames.greekVars.add(m[1]); }
  // ---------- parse ----------
  for (const row of exprRows) { const res = R(row.id); if (res.error || res.empty) continue; try { res.ast = liftLim(parseTokens(res.tokens, fnNames)); if (!res.ast) res.empty = true; } catch (e) { res.error = e.message; } }
  for (const row of rows) if (row.type === 'table') {
    const res = R(row.id);
    res.cols.forEach((c, i) => { if (c.error || !c.tokens.length) return; try { c.ast = parseTokens(c.tokens, fnNames); } catch (e) { c.error = e.message; } });
  }
  // ---------- definitions ----------
  const varDefs = new Map(), fnDefs = new Map(), dup = new Set();
  const addVar = (name, d) => { if (varDefs.has(name) || fnDefs.has(name)) dup.add(name); else varDefs.set(name, d); };
  for (const row of exprRows) {
    const res = R(row.id), a = res.ast; if (!a || res.error) continue;
    if (a.t === 'cmp' && a.ops.length === 1 && a.ops[0] === '=') {
      const [L, Rr] = a.items;
      if (L.t === 'call' && L.args.every(x => x.t === 'var') && !L.primes) {
        const params = L.args.map(x => x.n);
        if (new Set(params).size !== params.length) { res.error = 'Function parameters must be different'; continue; }
        if (params.some(p => CONSTS.has(p))) { res.error = 'Parameters can’t be constants like π'; continue; }
        res.kind = 'fndef'; res.name = L.n; res.params = params; res.body = Rr;
        if (fnDefs.has(L.n) || varDefs.has(L.n)) dup.add(L.n); else fnDefs.set(L.n, row.id);
      } else if (L.t === 'var' && !RESERVED.has(L.n)) {
        if (CONSTS.has(L.n)) { res.error = `'${L.n === 'pi' ? 'π' : L.n}' is a built-in constant`; continue; }
        if (FN[L.n] && !GREEK.includes(L.n)) { res.error = `'${L.n}' is a built-in function`; continue; }
        res.kind = 'vardef'; res.name = L.n; res.body = Rr; addVar(L.n, { kind: 'expr', id: row.id, body: Rr });
      }
    }
  }
  // table columns
  for (const row of rows) if (row.type === 'table') {
    const res = R(row.id);
    res.cols.forEach((c, i) => {
      if (!c.ast) return;
      if (c.ast.t === 'var' && !RESERVED.has(c.ast.n) && !CONSTS.has(c.ast.n) && !(i > 0 && (varDefs.has(c.ast.n) || fnDefs.has(c.ast.n)) && varDefs.get(c.ast.n)?.id !== row.id)) {
        c.data = true; addVar(c.ast.n, { kind: 'col', id: row.id, col: i });
      } else if (i === 0 && !(c.ast.t === 'var')) c.error = 'The first column must be a variable like x₁';
      else if (c.ast.t === 'var' && RESERVED.has(c.ast.n)) c.data = true; // x or y column: data, not a global variable
      else if (c.ast.t === 'var' && i > 0 && varDefs.has(c.ast.n)) c.computed = true;
      else c.computed = true;
    });
  }
  for (const name of dup) {
    for (const row of rows) { const res = R(row.id); if (res.name === name) { res.error = `'${dispName(name)}' is defined more than once`; res.kind = null; } if (res.cols) res.cols.forEach(c => { if (c.ast && c.ast.t === 'var' && c.ast.n === name && c.data) c.error = `'${dispName(name)}' is defined more than once`; }); }
    varDefs.delete(name); fnDefs.delete(name);
  }
  for (const [name, id] of fnDefs) { const r = R(id); DEFS[name] = { params: r.params, body: r.body }; }
  // regressions: params
  for (const row of exprRows) {
    const res = R(row.id), a = res.ast; if (!a || res.error) continue;
    if (a.t === 'cmp' && a.ops.includes('~')) {
      if (a.ops.length !== 1) { res.error = 'Regressions look like y₁ ~ mx₁ + b'; continue; }
      const fv = freeVars(a);
      const params = [...fv.vars].filter(v => !varDefs.has(v) && !RESERVED.has(v) && !CONSTS.has(v));
      res.kind = 'reg'; res.params = params;
      for (const p of params) addVar(p, { kind: 'reg', id: row.id });
    }
  }
  // ---------- dependency evaluation ----------
  const fnDepCache = new Map();
  function fnDeps(name, seen = new Set()) {
    if (fnDepCache.has(name)) return fnDepCache.get(name);
    if (seen.has(name)) return new Set(); seen.add(name);
    const d = DEFS[name]; const out = new Set(); if (!d) return out;
    const fv = freeVars(d.body, new Set(d.params));
    for (const v of fv.vars) if (varDefs.has(v)) out.add(v);
    for (const c of fv.calls) for (const v of fnDeps(c, seen)) out.add(v);
    fnDepCache.set(name, out); return out;
  }
  function depsOfNode(node, bound) {
    const fv = freeVars(node, bound), out = new Set();
    for (const v of fv.vars) if (varDefs.has(v)) out.add(v);
    for (const c of fv.calls) for (const v of fnDeps(c)) out.add(v);
    return out;
  }
  const missingIn = (node, allowed, bound) => {
    const fv = freeVars(node, bound), miss = [];
    for (const v of fv.vars) { if (CONSTS.has(v) || allowed.has(v) || varDefs.has(v)) continue; miss.push(v); }
    for (const c of fv.calls) if (!fnDefs.has(c)) miss.push(c);
    let bad = null;
    const walk = n => { if (!n || typeof n !== 'object') return; if (n.t === 'call' && DEFS[n.n] && DEFS[n.n].params.length !== n.args.length) bad = `'${n.n}' takes ${DEFS[n.n].params.length} argument${DEFS[n.n].params.length > 1 ? 's' : ''}`; children(n).forEach(walk); };
    walk(node);
    return { miss, bad };
  };
  const setMissing = (res, m) => {
    if (m.bad) { res.error = m.bad; return false; }
    if (!m.miss.length) return true;
    const user = m.miss.filter(v => !RESERVED.has(v));
    res.missing = user;
    res.error = user.length ? `Too many variables. Try defining ${user.map(v => `'${dispName(v)}'`).join(', ')}.`
      : m.miss.includes('t') ? '‘t’ is only for parametric curves like (cos t, sin t)'
      : (m.miss.includes('theta') || m.miss.includes('r')) ? 'Polar curves look like r = f(θ)'
      : `You can’t use '${dispName(m.miss[0])}' here`;
    return false;
  };
  const vstate = new Map();
  function evalVar(name) {
    const st = vstate.get(name); if (st === 2) return; const d = varDefs.get(name); if (!d) return;
    if (st === 1) { const res = R(d.id); res.error = `'${dispName(name)}' depends on itself`; G[name] = NaN; return; }
    vstate.set(name, 1);
    try {
      if (d.kind === 'expr') {
        const res = R(d.id);
        for (const x of depsOfNode(d.body)) evalVar(x);
        if (!res.error && setMissing(res, missingIn(d.body, new Set()))) { S.x = S.y = S.t = S.r = S.theta = NaN; G[name] = compile(d.body)(S, []); }
        else G[name] = NaN;
      } else if (d.kind === 'col') {
        const row = rows.find(r => r.id === d.id), res = R(d.id), c = row.cols[d.col];
        const cells = c.cells || [];
        let last = cells.length - 1; while (last >= 0 && !String(cells[last]).trim()) last--;
        const vals = [];
        for (let k = 0; k <= last; k++) vals.push(evalCell(cells[k], fnNames, evalVar));
        G[name] = vals; res.cols[d.col].values = vals;
      } else if (d.kind === 'reg') runRegression(R(d.id));
    } catch (e) { const res = R(d.id); if (!res.error) res.error = e instanceof PErr ? e.message : String(e.message || e); G[name] = NaN; }
    vstate.set(name, 2);
  }
  function runRegression(res) {
    if (res.done) return; res.done = true;
    const a = res.ast, [L, Rr] = a.items, params = res.params;
    for (const x of depsOfNode(a)) if (!params.includes(x)) evalVar(x);
    if (!setMissing(res, missingIn(a, new Set(params)))) { params.forEach(p => G[p] = NaN); return; }
    const ctx = mkCtx(); params.forEach((p, i) => ctx.P.set(p, i)); ctx.n = params.length;
    const fl = compile(L, ctx), fr = compile(Rr, ctx);
    S.x = S.y = NaN;
    const resid = p => { const lv = fl(S, p), rv = fr(S, p); return flat(bc2(SUB, lv, rv)).map(v => num(v) && isFinite(v) ? v : 1e100); };
    const r0 = flat(bc2(SUB, fl(S, params.map(() => 1)), fr(S, params.map(() => 1))));
    if (r0.length < 1) { res.error = 'Regressions need lists of data'; params.forEach(p => G[p] = NaN); return; }
    if (!params.length) { res.error = 'Nothing to fit — add a parameter like m or b'; return; }
    const fit = fitLM(resid, params.length);
    if (!fit) { res.error = 'Couldn’t fit this model'; params.forEach(p => G[p] = NaN); return; }
    params.forEach((p, i) => G[p] = fit.p[i]);
    const yl = nums(fl(S, fit.p)); const my = mean(yl); const sst = yl.reduce((s, v) => s + (v - my) ** 2, 0);
    res.reg = { params: params.map((p, i) => [p, fit.p[i]]), r2: sst > 0 ? 1 - fit.c / sst : NaN };
    // plot curve: replace the single list variable on the right with x
    const lists = [...freeVars(Rr).vars].filter(v => isArr(G[v]) && !params.includes(v));
    if (L.t === 'var' && lists.length === 1) {
      const body = subst(Rr, new Map([[lists[0], { t: 'var', n: 'x' }]]));
      res.plotBody = body;
      // linear-ish correlation for y~mx+b
      if (isArr(G[L.n])) res.reg.r = res.params.length === 2 ? corr(G[lists[0]], G[L.n]) : undefined;
    }
  }
  // ---------- compile user functions ----------
  for (const [name, id] of fnDefs) {
    const res = R(id);
    const m = missingIn(res.body, new Set(res.params));
    if (!setMissing(res, m)) { fnDefs.delete(name); continue; }
    let base = null;
    const brow = rows.find(r => r.id === id);
    if (brow && Array.isArray(brow.base)) {
      base = [];
      const ctxB = mkCtx(); res.params.forEach((p, i) => ctxB.P.set(p, i)); ctxB.n = res.params.length;
      if (res.params.length === 1) for (const al of ['x', 'n', 't']) if (!ctxB.P.has(al)) ctxB.P.set(al, 0);
      const norm = t => String(t).trim().replace(/≤|=</g, '\\le ').replace(/≥|=>/g, '\\ge ').replace(/π/g, '\\pi ').replace(/θ/g, '\\theta ').replace(/·/g, '*');
      for (const b of brow.base) {
        if (!b || !String(b.a ?? '').trim() || !String(b.v ?? '').trim()) continue;
        try {
          const vf = compile(parseTokens(lex(norm(b.v)), fnNames), ctxB);
          const aAst = parseTokens(lex(norm(b.a)), fnNames);
          if (aAst && aAst.t === 'cmp' && !aAst.ops.includes('=') && !aAst.ops.includes('~')) { base.push({ cond: compileCmp(aAst, ctxB), vf }); continue; }
          const as = norm(b.a).split(',').map(t => compile(parseTokens(lex(t.trim()), fnNames)));
          if (as.length === res.params.length) base.push({ as, vf });
        } catch (e) { }
      }
    }
    res.recursive = isRecursive(name); res.ownBase = JSON.stringify(res.body).includes('"t":"pw"');
    try { UF[name] = mkUF(res.body, res.params, name, base); }
    catch (e) { res.error = e.message; fnDefs.delete(name); }
  }
  // derivative functions f', f'' ... referenced anywhere
  const primeRefs = new Set();
  const scan = n => { if (!n || typeof n !== 'object') return; if (n.t === 'call' && n.primes) primeRefs.add(n.n + '|' + n.primes); children(n).forEach(scan); };
  for (const row of exprRows) scan(R(row.id).ast);
  for (const row of rows) if (row.type === 'table') R(row.id).cols.forEach(c => scan(c.ast));
  for (const k of primeRefs) {
    const [name, pr] = k.split('|'); if (!fnDefs.has(name)) continue;
    try { UF[name + "'".repeat(+pr)] = mkUF(derivBody(name, +pr), DEFS[name].params); } catch (e) { }
  }
  for (const n of varDefs.keys()) evalVar(n);
  for (const row of exprRows) { const res = R(row.id); if (res.kind === 'reg' && !res.done && !res.error) runRegression(res); }
  // ---------- classify ----------
  for (const row of exprRows) {
    const res = R(row.id);
    if (res.error || res.empty) continue;
    try { (E.mode === '3d' ? classify3D : classify)(row, res, items, { varDefs, setMissing, missingIn, evalVar }); }
    catch (e) { res.error = e instanceof PErr ? e.message : String(e.message || e); }
    // a vector or matrix multiplied by x (e.g. a stray x before vector(…)) can't be graphed against x
    if (!res.error && res.kind !== 'fndef') { try { const node = rowExpr(res); if (node && used(node).has('x')) { const sv = { x: S.x, y: S.y, z: S.z }; S.x = 0.37; S.y = 0.41; S.z = 0.23; let v; try { v = compile(node)(S, []); } finally { Object.assign(S, sv); } if (v instanceof Vec || v instanceof Mat || (isArr(v) && v.some(q => q instanceof Vec))) { res.error = `This gives a ${v instanceof Mat ? 'matrix' : 'vector'} for each x, which can't be graphed. Is the x by itself a typo?`; for (let k = items.length - 1; k >= 0; k--) if (items[k].id === res.id) items.splice(k, 1); res.graph = false; } } } catch (e) { } }
    try { res.deps = [...depsOfNode(res.kind === 'fndef' ? res.body : res.ast, res.kind === 'fndef' ? new Set(res.params) : undefined)]; } catch (e) { res.deps = []; }
    if (!res.error && E.cas) {
      try { const sy = symbolicOf(res, varDefs); if (sy) res.sym = sy; } catch (e) { }
      try { const node = rowExpr(res), lt = node && node.t === 'fn' && node.n === 'laplace' && E.laplaceTex(node, res.kind === 'fndef' ? res.params : []); if (lt && res.kind === 'fndef') res.sym = lt; else if (lt && node.args[1].t === 'var' && node.args[1].n === 's') res.sym = lt; } catch (e) { }
      try { if (typeof res.value === 'number' && isFinite(res.value) && !res.slider) { res.exact = exactOf(res, varDefs, res.value); res.frac = E.cas.fraction(res.value); } } catch (e) { }
      try {
        if (isC(res.value) && isFinite(res.value.re) && isFinite(res.value.im)) {
          const part = v => Math.abs(v) < 1e-14 ? null : (E.cas.exactNumber(Math.abs(v)) || null);
          const re = part(res.value.re), im = part(res.value.im);
          if ((re || Math.abs(res.value.re) < 1e-14) && im) {
            const imL = im === '1' ? 'i' : /[+-]/.test(im.slice(1)) ? `\\left(${im}\\right)i` : `${im}i`;
            res.exact = (re ? (res.value.re < 0 ? '-' : '') + re : '') + (res.value.im < 0 ? '-' : re ? '+' : '') + imL;
          }
        }
      } catch (e) { }
    }
    if (res.error && res.missing && res.missing.length === 1 && res.missing[0] === 's') {
      try { const node = rowExpr(res), lt = node && node.t === 'fn' && node.n === 'laplace' && node.args[1].t === 'var' && node.args[1].n === 's' && E.laplaceTex(node, []); if (lt) { res.sym = lt; delete res.error; delete res.missing; } } catch (e) { }
    }
    // CAS: undefined variables give an algebraic answer instead of an error (sliders are still offered)
    if (res.error && res.missing && res.missing.length && E.cas && res.ast && res.kind !== 'reg' && res.kind !== 'fndef' && res.kind !== 'vardef' && !(res.ast.t === 'cmp') && res.ast.t !== 'tuple') {
      try { const sy = freeSymbolic(res, varDefs); if (sy) { res.sym = sy; res.symFree = true; res.cerr = res.error; delete res.error; } } catch (e) { }
    }
  }
  for (const row of rows) if (row.type === 'table') {
    try { classifyTable(row, R(row.id), items, { varDefs, setMissing, missingIn, fnNames, evalVar }); }
    catch (e) { R(row.id).error = e.message; }
  }
  return { results, items };
}
// User functions. Recursive ones (f(n) = {n=0: 1, n·f(n−1)}) are memoised, share one depth limit
// with any function they call, and warm their memo bottom-up so deep integer recursion doesn't
// overflow the stack.
let ufDepth = 0;
function isHeavy(body) { let k = 0, h = false; const w = m => { if (!m || typeof m !== 'object' || h) return; k++; if (k > 40 || ['sum', 'integral', 'lim', 'deriv', 'nd', 'call', 'fref'].includes(m.t) || (m.t === 'fn' && XF[m.n])) h = true; children(m).forEach(w); }; w(body); return h || k > 40; }
const UF_MAX_DEPTH = 1000;
let curLimit = UF_MAX_DEPTH, hitLimit = false;
function isRecursive(name) {
  const seen = new Set(), stack = [name];
  while (stack.length) {
    const d = DEFS[stack.pop()]; if (!d) continue;
    for (const c of freeVars(d.body, new Set(d.params)).calls) { if (c === name) return true; if (!seen.has(c)) { seen.add(c); stack.push(c); } }
  }
  return false;
}
function mkUF(body, params, name, base) {
  const ctx = mkCtx(); params.forEach((p, i) => ctx.P.set(p, i)); ctx.n = params.length;
  const f = compile(body, ctx);
  const call = (S, A) => {
    if (ufDepth >= curLimit) { hitLimit = true; return NaN; }
    ufDepth++;
    try { return f(S, A); } catch (e) { if (e instanceof RangeError) return NaN; throw e; } finally { ufDepth--; }
  };
  if (!name || !isRecursive(name)) {
    if (!isHeavy(body)) return call;
    const memo = new Map();
    return (S, A) => {
      if (A.length === 1 ? typeof A[0] !== 'number' : !A.every(num)) return call(S, A);
      const key = A.length === 1 ? A[0] : A.join(','); let v = memo.get(key);
      if (v === undefined) { v = call(S, A); if (memo.size > 50000) memo.clear(); memo.set(key, v); }
      return v;
    };
  }
  const memo = new Map(); let warming = false, bases = null, fails = 0, limit = UF_MAX_DEPTH;
  const mcall = (S, A) => {
    let key = null;
    if (A.every(num)) {
      key = A.length === 1 ? A[0] : A.join(','); const v = memo.get(key); if (v !== undefined) return v;
      if (base && base.length) {
        if (!bases) { bases = []; for (const b of base) { if (b.cond) { bases.push(b); continue; } try { const as = b.as.map(f => f(S, [])); if (as.every(num)) bases.push({ as, vf: b.vf }); } catch (e) { } } }
        for (const b of bases) {
          const hit = b.cond ? b.cond(S, A) === true : b.as.every((x, i) => Math.abs(x - A[i]) <= 1e-12 * Math.max(1, Math.abs(x)));
          if (hit) { let v; try { v = b.vf(S, A); } catch (e) { v = NaN; } memo.set(key, v); return v; }
        }
      }
    }
    if (key !== null && ufDepth === 0 && !warming && A.length === 1 && Math.abs(A[0]) > 60 && Math.abs(A[0]) <= 1e6) {
      // fill the memo in steps so each evaluation only recurses a little
      warming = true; const n = A[0], sg = Math.sign(n);
      try { for (let k = n - sg * 50 * Math.floor(Math.abs(n) / 50); Math.abs(k) < Math.abs(n) - 1e-9; k += 50 * sg) mcall(S, [k]); } finally { warming = false; }
    }
    const top = ufDepth === 0, saved = curLimit;
    if (top) curLimit = limit;
    let v; try { v = call(S, A); } finally { if (top) { if (hitLimit) { hitLimit = false; if (++fails > 12) limit = 60; } curLimit = saved; } }
    if (key !== null) { if (memo.size > 200000) memo.clear(); memo.set(key, v); }
    return v;
  };
  return mcall;
}
function evalCell(text, fnNames, evalVar) {
  const s = String(text).trim(); if (!s) return NaN;
  try {
    const a = parseTokens(lex(s), fnNames); if (!a) return NaN;
    for (const v of freeVars(a).vars) evalVar(v);
    S.x = S.y = NaN; const v = compile(a)(S, []); return num(v) ? v : NaN;
  } catch (e) { return NaN; }
}

const JUMP_FNS = new Set(['step', 'heaviside', 'rect', 'square', 'sawtooth']);
function hasJumpFn(n, d = 0) { if (!n || typeof n !== 'object' || d > 30) return false; if (n.t === 'fn' && JUMP_FNS.has(n.n)) return true; if ((n.t === 'call' || n.t === 'fref') && DEFS[n.n] && hasJumpFn(DEFS[n.n].body, d + 1)) return true; return children(n).some(c => hasJumpFn(c, d + 1)); }
const SIG_PARAMS = new Set(['t', 'n', 'k', 'omega', 'w', 's', 'tau']);
const used = n => new Set([...freeVars(n).vars].filter(v => RESERVED.has(v)));
const onlyUses = (n, allowed) => { for (const v of used(n)) if (!allowed.includes(v)) return false; return true; };
function splitList(f0, probes) { // f returns value; returns array of scalar functions
  const cache = new Map(); let lx = NaN, lv;
  const f = x => { if (x === lx) return lv; let v = cache.get(x); if (v === undefined) { v = f0(x); if (isArr(v)) { if (cache.size > 40000) cache.clear(); cache.set(x, v); } } lx = x; lv = v; return v; };
  let len = 0;
  for (const pr of probes) { try { const v = f(pr); if (isArr(v)) len = Math.max(len, v.length); } catch (e) { } }
  const re = v => typeof v === 'number' ? v : (isC(v) && Math.abs(v.im) <= 1e-9 * Math.max(1, Math.abs(v.re))) ? v.re : NaN;
  if (!len) return [x => re(f0(x))];
  const out = [];
  for (let i = 0; i < Math.min(len, 100); i++) out.push(x => { const v = f(x); return isArr(v) ? re(v[i]) : re(v); });
  return out;
}
function classify(row, res, items, env) {
  const a = res.ast, base = { row, id: row.id };
  const ALL = new Set(['x', 'y', 'r', 'theta']);
  const mkF = (node, vname) => { const f = compile(node); return u => { S[vname] = u; return f(S, []); }; };
  const pushFx = (type, f, op, extra = {}) => { const fs = splitList(f, [0.123, 1.234, -2.71]);
    if (type === 'fx' && (hasJumpFn(res.kind === 'fndef' ? res.body : a) || (res.kind === 'fndef' && res.params.length === 1 && ['t', 'tau'].includes(res.params[0])))) extra = { ...extra, jumps: true };
    if (type === 'fx' && fs.length === 1) { for (const pr of [0.123, 1.234, -2.71, 0.5, 3.3]) { let v; try { v = f(pr); } catch (e) { } if (isC(v) && Math.abs(v.im) > 1e-9 * Math.max(1, Math.abs(v.re))) { extra = { ...extra, cplx: true }; break; } } } fs.forEach((g, i) => items.push({ ...base, type, f: g, op, sub: i, ...extra, ...(fs.length === 1 && type === 'fx' ? { fre: x => { const v = f(x); return isC(v) ? v.re : num(v) ? v : NaN; }, fim: x => { const v = f(x); return isC(v) ? v.im : num(v) ? 0 : NaN; } } : {}) })); res.graph = true; };
  if (res.kind === 'vardef') {
    const Rr = res.body, v = G[res.name];
    if (isNumLit(Rr) && typeof v === 'number') { res.slider = { name: res.name, value: numLitVal(Rr), lit: Rr.t === 'num' ? Rr.s : '-' + Rr.a.s }; return; }
    if (v instanceof Pt || (isArr(v) && v.length && v[0] instanceof Pt)) { pushPoints(res, base, items, v, Rr); return; }
    if (v instanceof Poly || (isArr(v) && v[0] instanceof Poly)) { items.push({ ...base, type: 'poly', polys: isArr(v) ? v : [v] }); res.graph = true; return; }
    if (special2D(res, base, items, v)) return;
    res.value = v; return;
  }
  if (res.kind === 'fndef') {
    const f = UF[res.name]; if (!f) return; const p = res.params;
    if (p.length === 1 && (p[0] === 'z' || p[0] === 's') && E.complex) { items.push({ ...base, type: 'domain', f: (re, im) => f(S, [C(re, im)]) }); res.graph = true; res.complexFn = true; }
    else if (p.length === 1 && ['x', 't', 'omega', 'w', 'tau'].includes(p[0])) { pushFx('fx', x => f(S, [x]), '='); if (p[0] !== 'x') res.sigVar = p[0]; }
    else if (p.length === 1 && (p[0] === 'n' || p[0] === 'k')) { items.push({ ...base, type: 'stem', f: n => { const v = f(S, [n]); return num(v) ? v : isC(v) && Math.abs(v.im) < 1e-9 * Math.max(1, Math.abs(v.re)) ? v.re : NaN; } }); res.graph = true; res.sigVar = p[0]; }
    else if (p.length === 1 && p[0] === 'y') pushFx('fy', y => f(S, [y]), '=');
    return;
  }
  if (res.kind === 'reg') {
    if (res.plotBody) { const f = compile(res.plotBody); pushFx('fx', x => { S.x = x; return f(S, []); }, '='); }
    res.graph = !!res.plotBody; return;
  }
  if (a.t === 'cmp') {
    const ops = a.ops;
    if (!env.setMissing(res, env.missingIn(a, ALL))) return;
    if (ops.length === 1) {
      const [L, Rr] = a.items, op = ops[0];
      if (isV(L, 'y') && onlyUses(Rr, ['x'])) return pushFx('fx', mkF(Rr, 'x'), op);
      if (isV(Rr, 'y') && onlyUses(L, ['x'])) return pushFx('fx', mkF(L, 'x'), flipOp(op));
      if (isV(L, 'x') && onlyUses(Rr, ['y'])) return pushFx('fy', mkF(Rr, 'y'), op);
      if (isV(Rr, 'x') && onlyUses(L, ['y'])) return pushFx('fy', mkF(L, 'y'), flipOp(op));
      if (isV(L, 'r') && onlyUses(Rr, ['theta']) && op === '=') { pushFx('polar', mkF(Rr, 'theta'), '='); res.domain = 'θ'; return; }
      if (isV(Rr, 'r') && onlyUses(L, ['theta']) && op === '=') { pushFx('polar', mkF(L, 'theta'), '='); res.domain = 'θ'; return; }
      const u = new Set([...used(L), ...used(Rr)]);
      if (!u.size) { S.x = NaN; const lv = compile(L)(S, []), rv = compile(Rr)(S, []); res.value = op === '=' ? undefined : undefined; res.truth = cmpOp(op, lv, rv); return; }
      const fl = compile(L), fr = compile(Rr), pol = u.has('r') || u.has('theta');
      const g = (x, y) => { S.x = x; S.y = y; if (pol) { S.r = Math.hypot(x, y); S.theta = Math.atan2(y, x) / E.ANG; } const p = fl(S, []), q = fr(S, []); return typeof p === 'number' && typeof q === 'number' ? p - q : NaN; };
      if (op === '=') items.push({ ...base, type: 'implicit', g });
      else { const strict = op === '<' || op === '>', sg = (op === '<' || op === '<=') ? -1 : 1; items.push({ ...base, type: 'ineq', bounds: [{ g, strict }], test: (x, y) => { const v = g(x, y); return sg > 0 ? (strict ? v > 0 : v >= 0) : (strict ? v < 0 : v <= 0); } }); }
      res.graph = true; return;
    }
    if (ops.includes('=')) throw new PErr('Chained equations aren’t supported');
    const u = new Set(a.items.flatMap(i => [...used(i)])), pol = u.has('r') || u.has('theta');
    const fs = a.items.map(i => compile(i));
    // a < y < b with only x on the outside: explicit band
    const set = (x, y) => { S.x = x; S.y = y; if (pol) { S.r = Math.hypot(x, y); S.theta = Math.atan2(y, x) / E.ANG; } };
    const bounds = ops.map((op, i) => ({ strict: op === '<' || op === '>', g: (x, y) => { set(x, y); const p = fs[i](S, []), q = fs[i + 1](S, []); return num(p) && num(q) ? p - q : NaN; } }));
    const test = (x, y) => { set(x, y); let p = fs[0](S, []); for (let i = 0; i < ops.length; i++) { const q = fs[i + 1](S, []); if (!cmpOp(ops[i], p, q)) return false; p = q; } return true; };
    items.push({ ...base, type: 'ineq', bounds, test }); res.graph = true; return;
  }
  if (a.t === 'tuple' && a.items.length === 2 && [...used(a)].includes('t')) {
    if (!env.setMissing(res, env.missingIn(a, new Set(['t'])))) return;
    const fx = compile(a.items[0]), fy = compile(a.items[1]);
    const fxs = splitList(t => { S.t = t; return fx(S, []); }, [0.1, 0.7]), fys = splitList(t => { S.t = t; return fy(S, []); }, [0.1, 0.7]);
    const n = Math.max(fxs.length, fys.length);
    for (let i = 0; i < n; i++) items.push({ ...base, type: 'param', fx: fxs[Math.min(i, fxs.length - 1)], fy: fys[Math.min(i, fys.length - 1)], sub: i });
    res.graph = true; res.domain = 't'; return;
  }
  { const u0 = used(a); if (u0.has('t') && !u0.has('x') && !u0.has('z') && !u0.has('y')) {
    if (!env.setMissing(res, env.missingIn(a, new Set(['t'])))) return;
    const f = compile(a); let pv; try { S.t = 0.37; pv = f(S, []); } catch (e) { }
    if (pv instanceof Pt) { // vector form of a line or curve: r(t) = p + t·d
      const P = t => { S.t = t; const q = f(S, []); return q instanceof Pt ? q : null; };
      items.push({ ...base, type: 'param', fx: t => { const q = P(t); return q ? q.x : NaN; }, fy: t => { const q = P(t); return q ? q.y : NaN; }, sub: 0, tdef: [-10, 10] }); res.graph = true; res.domain = 't'; res.ddef = [-10, 10]; return;
    }
    res.sigVar = 't'; return pushFx('fx', mkF(a, 't'), '='); } }
  if (!env.setMissing(res, env.missingIn(a, new Set(['x', 'z'])))) return;
  if (used(a).has('z')) { if (used(a).has('x')) throw new PErr('Use either x (real graph) or z (complex function), not both'); const f = compile(a); items.push({ ...base, type: 'domain', f: (re, im) => { S.z = C(re, im); return f(S, []); } }); res.graph = true; res.complexFn = true; return; }
  if (used(a).has('x')) return pushFx('fx', mkF(a, 'x'), '=');
  S.x = S.y = NaN;
  const v = compile(a)(S, []);
  if (special2D(res, base, items, v)) { if (!(v instanceof PZ || v instanceof NQ)) res.value = v; return; }
  if (v instanceof Pt || (isArr(v) && v.length && v[0] instanceof Pt)) { pushPoints(res, base, items, v, a); return; }
  if (v instanceof Poly || (isArr(v) && v.length && v[0] instanceof Poly)) { items.push({ ...base, type: 'poly', polys: isArr(v) ? v : [v] }); res.graph = true; return; }
  if (v instanceof Dist) { const d = v; items.push({ ...base, type: 'fx', op: '=', f: x => distPdf(d, d.kind === 'binomial' || d.kind === 'poisson' ? Math.round(x) : x), sub: 0 }); res.graph = true; return; }
  res.value = v;
}
function special2D(res, base, items, v) {
  const L = isArr(v) ? v : [v];
  if (L.length && L.every(isC)) { items.push({ ...base, type: 'points', pts: L.map(c => new Pt(c.re, c.im)) }); res.graph = true; res.point = true; res.value = v; return true; }
  if (L.length && L.every(x => x instanceof Vec)) { items.push({ ...base, type: 'vectors', vecs: L }); res.graph = true; res.vector = true; return true; }
  if (v instanceof Xform) { items.push({ ...base, type: 'xform', m: v.m }); res.graph = true; return true; }
  if (v instanceof PZ) {
    items.push({ ...base, type: 'pz', poles: v.poles.map(toC), zeros: v.zeros.map(toC) }); res.graph = true;
    const L = a => a.length ? a.map(cTex).join(',\\ ') : '\\text{none}';
    res.sym = `\\text{poles: }${L(v.poles)}\\quad\\text{zeros: }${L(v.zeros)}`; res.symNoEq = true; return true;
  }
  if (v instanceof NQ) { const f = v.f, w = t => Math.tan(Math.PI * t / 2); items.push({ ...base, type: 'param', fx: t => toC(f(w(t))).re, fy: t => toC(f(w(t))).im, trange: [-0.9995, 0.9995], sub: 0 }); res.graph = true; res.domain = 'ω'; return true; }
  return false;
}
function classify3D(row, res, items, env) {
  const a = res.ast, base = { row, id: row.id };
  const ALL = new Set(['x', 'y', 'z', 'r', 'theta', 'rho', 'phi']);
  const add = it => { items.push({ ...base, ...it }); res.graph = true; };
  const sph = (x, y, z) => { S.x = x; S.y = y; S.z = z; S.r = Math.hypot(x, y); S.rho = Math.hypot(x, y, z); S.theta = Math.atan2(y, x) / E.ANG; S.phi = Math.acos(z / (S.rho || 1)) / E.ANG; };
  const val3 = (v) => {
    const L = isArr(v) ? v : [v];
    if (L.length && L.every(p => p instanceof Pt)) { add({ type: '3d', g: { type: 'points', pts: L.map(p => [p.x, p.y, p.z || 0]) } }); res.point = true; return true; }
    if (L.length && L.every(p => p instanceof Vec)) { add({ type: '3d', g: { type: 'vectors', vecs: L.map(q => ({ from: [q.from.x, q.from.y, q.from.z || 0], to: [q.to.x, q.to.y, q.to.z || 0] })) } }); res.vector = true; return true; }
    if (L.length && L.every(isC)) { add({ type: '3d', g: { type: 'points', pts: L.map(c => [c.re, c.im, 0]) } }); res.point = true; res.value = v; return true; }
    if (v instanceof PZ) { const pts = [...v.poles, ...v.zeros].map(toC).map(c => [c.re, c.im, 0]); if (pts.length) add({ type: '3d', g: { type: 'points', pts } }); const T = a => a.length ? a.map(cTex).join(',\\ ') : '\\text{none}'; res.sym = `\\text{poles: }${T(v.poles)}\\quad\\text{zeros: }${T(v.zeros)}`; res.symNoEq = true; res.point = true; return true; }
    if (v instanceof Xform) { const M = v.m, cols = [0, 1, 2].map(j => [0, 1, 2].map(i => M.r === 3 ? M.rows[i][j] : (i < 2 && j < 2 ? M.rows[i][j] : (i === j ? 1 : 0)))); const P = (x, y, z) => [0, 1, 2].map(i => cols[0][i] * x + cols[1][i] * y + cols[2][i] * z); const segs = []; for (const [p, q] of [[[0,0,0],[1,0,0]],[[0,0,0],[0,1,0]],[[0,0,0],[0,0,1]],[[1,0,0],[1,1,0]],[[1,0,0],[1,0,1]],[[0,1,0],[1,1,0]],[[0,1,0],[0,1,1]],[[0,0,1],[1,0,1]],[[0,0,1],[0,1,1]],[[1,1,0],[1,1,1]],[[1,0,1],[1,1,1]],[[0,1,1],[1,1,1]]]) segs.push([P(...p), P(...q)]); add({ type: '3d', g: { type: 'segments', segs } }); items.push({ ...base, type: '3d', g: { type: 'vectors', vecs: cols.map(c => ({ from: [0, 0, 0], to: c })) } }); return true; }
    return false;
  };
  if (res.kind === 'vardef') { const Rr = res.body, v = G[res.name]; if (isNumLit(Rr) && num(v)) { res.slider = { name: res.name, value: numLitVal(Rr), lit: '' }; return; } if (val3(v)) return; res.value = v; return; }
  const cplx = w => { add({ type: '3d', g: { type: 'surface', axis: 'z', w } }); res.complexFn = true; };
  if (res.kind === 'fndef' && res.params.length === 1 && (res.params[0] === 'z' || res.params[0] === 's') && E.complex) { const f = UF[res.name]; if (f) cplx((x, y) => f(S, [C(x, y)])); return; }
  if (res.kind === 'fndef') { const f = UF[res.name]; if (!f) return; const p = res.params; if (p.length === 2 && p[0] === 'x' && p[1] === 'y') add({ type: '3d', g: { type: 'surface', axis: 'z', f: (x, y) => { const v = f(S, [x, y]); return num(v) ? v : NaN; } } }); return; }
  if (res.kind === 'reg') return;
  const num3 = (f) => (...xs) => { const v = f(...xs); return num(v) ? v : NaN; };
  if (a.t === 'cmp') {
    if (!env.setMissing(res, env.missingIn(a, ALL))) return;
    if (a.ops.length !== 1 || a.ops[0] !== '=') throw new PErr('3D inequalities aren’t supported yet');
    const [L, Rr] = a.items;
    const ex = (lv, rv, axis, va, vb) => { if (isV(lv, axis) && onlyUses(rv, [va, vb])) { const f = compile(rv); add({ type: '3d', g: { type: 'surface', axis, f: num3((p, q) => { S[va] = p; S[vb] = q; return f(S, []); }) } }); return true; } return false; };
    for (const [l, r] of [[L, Rr], [Rr, L]]) {
      if (ex(l, r, 'z', 'x', 'y') || ex(l, r, 'x', 'y', 'z') || ex(l, r, 'y', 'x', 'z')) return;
      if (isV(l, 'rho') && onlyUses(r, ['theta', 'phi'])) { const f = compile(r); add({ type: '3d', g: { type: 'paramSurface', u: [0, 2 * Math.PI], v: [0, Math.PI], f: (th, ph) => { S.theta = th / E.ANG; S.phi = ph / E.ANG; const p = f(S, []); return num(p) ? [p * Math.sin(ph) * Math.cos(th), p * Math.sin(ph) * Math.sin(th), p * Math.cos(ph)] : [NaN, NaN, NaN]; } } }); res.coord = 'spherical'; return; }
      if (isV(l, 'r') && onlyUses(r, ['theta', 'z'])) { const f = compile(r); add({ type: '3d', g: { type: 'paramSurface', u: [0, 2 * Math.PI], v: [-10, 10], cyl: true, f: (th, z) => { S.theta = th / E.ANG; S.z = z; const p = f(S, []); return num(p) ? [p * Math.cos(th), p * Math.sin(th), z] : [NaN, NaN, NaN]; } } }); res.coord = 'cylindrical'; return; }
      if (isV(l, 'z') && onlyUses(r, ['r', 'theta']) && used(r).size) { const f = compile(r); add({ type: '3d', g: { type: 'paramSurface', u: [0, 10], v: [0, 2 * Math.PI], f: (rr, th) => { S.r = rr; S.theta = th / E.ANG; const p = f(S, []); return num(p) ? [rr * Math.cos(th), rr * Math.sin(th), p] : [NaN, NaN, NaN]; } } }); res.coord = 'cylindrical'; return; }
    }
    const fl = compile(L), fr = compile(Rr), uu = new Set([...used(L), ...used(Rr)]);
    const polar = uu.has('r') || uu.has('rho') || uu.has('theta') || uu.has('phi');
    add({ type: '3d', g: { type: 'implicit', g: (x, y, z) => { if (polar) sph(x, y, z); else { S.x = x; S.y = y; S.z = z; } const p = fl(S, []), q = fr(S, []); return typeof p === 'number' && typeof q === 'number' ? p - q : NaN; } } });
    return;
  }
  if (a.t !== 'tuple' && a.t !== 'cmp') {
    const u0 = used(a), hasUV = u0.has('u') || u0.has('v');
    if ((hasUV || u0.has('t')) && !u0.has('x') && !u0.has('y') && !u0.has('z')) {
      const vars = hasUV ? new Set(['u', 'v']) : new Set(['t']);
      if (!env.setMissing(res, env.missingIn(a, vars))) return;
      const f = compile(a), arr = q => q instanceof Pt ? [q.x, q.y, q.z ?? 0] : [NaN, NaN, NaN];
      if (hasUV) add({ type: '3d', g: { type: 'paramSurface', u: [row.umin ?? -10, row.umax ?? 10], v: [row.vmin ?? -10, row.vmax ?? 10], f: (uu, vv) => { S.u = uu; S.v = vv; return arr(f(S, [])); } } });
      else add({ type: '3d', g: { type: 'curve', t: [row.tmin ?? -10, row.tmax ?? 10], f: t => { S.t = t; return arr(f(S, [])); } } });
      res.domain = hasUV ? 'uv' : 't'; res.ddef = [-10, 10]; return;
    }
  }
  if (a.t === 'tuple' && a.items.length === 3) {
    const u = used(a);
    if (u.has('u') || u.has('v')) {
      if (!env.setMissing(res, env.missingIn(a, new Set(['u', 'v'])))) return;
      const fs = a.items.map(i => compile(i));
      add({ type: '3d', g: { type: 'paramSurface', u: [row.umin ?? 0, row.umax ?? 1], v: [row.vmin ?? 0, row.vmax ?? 1], f: (uu, vv) => { S.u = uu; S.v = vv; return fs.map(f => { const q = f(S, []); return num(q) ? q : NaN; }); } } }); res.domain = 'uv'; return;
    }
    if (u.has('t')) {
      if (!env.setMissing(res, env.missingIn(a, new Set(['t'])))) return;
      const fs = a.items.map(i => compile(i));
      add({ type: '3d', g: { type: 'curve', t: [row.tmin ?? 0, row.tmax ?? 1], f: t => { S.t = t; return fs.map(f => { const q = f(S, []); return num(q) ? q : NaN; }); } } }); res.domain = 't'; return;
    }
  }
  if (E.complex && a.t !== 'cmp' && a.t !== 'tuple') {
    const u0 = used(a);
    if (u0.has('z') && !u0.has('x') && !u0.has('y')) {
      if (!env.setMissing(res, env.missingIn(a, new Set(['z'])))) return;
      const f = compile(a); cplx((x, y) => { S.z = C(x, y); return f(S, []); }); return;
    }
  }
  if (!env.setMissing(res, env.missingIn(a, new Set(['x', 'y'])))) return;
  const u = used(a);
  if (u.has('x') || u.has('y')) { const f = compile(a); add({ type: '3d', g: { type: 'surface', axis: 'z', f: num3((x, y) => { S.x = x; S.y = y; return f(S, []); }) } }); return; }
  S.x = S.y = S.z = NaN;
  const v = compile(a)(S, []);
  if (val3(v)) { if (v instanceof Vec || v instanceof Pt) res.value = v; return; }
  res.value = v;
}
function hasSym(n) { let f = false; const w = m => { if (!m || typeof m !== 'object' || f) return; if (m.t === 'deriv' || (m.t === 'integral' && m.lo === null) || (m.t === 'call' && (m.primes || m.ord)) || (m.t === 'fn' && ['simplify', 'expand', 'factor'].includes(m.n))) f = true; children(m).forEach(w); }; w(n); return f; }
// Symbolic evaluation: inline user functions and constant variable definitions, then let the CAS
// do derivatives, antiderivatives, closed-form sums, exact definite integrals and limits.
function symbolicTransform(node, varDefs) {
  const C = E.cas; let indefinite = false, unresolved = false, depth = 0; const inl = new Set();
  const ordOf = o => { S.x = NaN; const kv = compile(o)(S, []); if (!Number.isFinite(kv)) throw new Error('order'); return Math.round(kv); };
  const X = n => {
    if (!n || typeof n !== 'object') return n;
    if (++depth > 3000) throw new Error('too deep');
    switch (n.t) {
      case 'var': {
        const d = varDefs && varDefs.get(n.n);
        if (d && d.kind === 'expr' && !inl.has(n.n)) { const v = G[n.n]; if (num(v) || isC(v)) { inl.add(n.n); const r = { t: 'group', a: X(clone(d.body)) }; inl.delete(n.n); return r; } }
        return n;
      }
      case 'deriv': { const k = n.ord ? ordOf(n.ord) : 1; let d = X(n.a); for (let j = 0; j < k; j++) d = C.derivative(d, n.v); if (!d) throw new Error('d'); return d; }
      case 'integral': {
        if (n.lo === null) { const b = X(n.body), r = C.integrate(b, n.v); if (!r) throw new Error('no antiderivative'); indefinite = true; return r; }
        const b = X(n.body), lo = X(n.lo), hi = X(n.hi);
        const r = C.definiteIntegral ? C.definiteIntegral(b, n.v, lo, hi) : null;
        if (r) return r; unresolved = true; return { ...n, body: b, lo, hi };
      }
      case 'sum': {
        const b = X(n.body), lo = X(n.lo), hi = X(n.hi);
        const r = !n.prod && C.sumClosedForm ? C.sumClosedForm(b, n.v, lo, hi) : null;
        if (r) return r; unresolved = true; return { ...n, body: b, lo, hi };
      }
      case 'lim': {
        const a = X(n.a), to = X(n.to);
        const r = C.limit ? C.limit(a, n.v, to, n.side || 0) : null;
        if (r) return r; unresolved = true; return { ...n, a, to };
      }
      case 'call': {
        const def = DEFS[n.n]; if (!def) return n;
        const k = n.ord ? ordOf(n.ord) : (n.primes || 0);
        let body = def.body; for (let j = 0; j < k; j++) body = C.derivative(body, def.params[0]);
        if (!body) throw new Error('d');
        return X(subst(body, new Map(def.params.map((p, i) => [p, { t: 'group', a: X(n.args[i]) }]))));
      }
      case 'fn': if (n.n === 'simplify') return C.simplify(X(n.args[0])); if (n.n === 'expand') return C.expand(X(n.args[0])); if (n.n === 'factor') return C.factor(X(n.args[0])); break;
      case 'nd': unresolved = true; break;
    }
    const o = { ...n };
    for (const k of ['a', 'b', 'body', 'lo', 'hi', 'to', 'def', 'i', 'ord']) if (n[k] && typeof n[k] === 'object') o[k] = X(n[k]);
    if (n.args) o.args = n.args.map(X); if (n.items) o.items = n.items.map(X);
    if (n.cases) o.cases = n.cases.map(c => ({ c: X(c.c), v: c.v ? X(c.v) : null }));
    return o;
  };
  const r = C.simplify(X(node)); if (!r) return null;
  return { ast: r, indefinite, unresolved };
}
const UNRESOLVED_T = new Set(['sum', 'integral', 'lim', 'deriv', 'nd', 'index', 'list', 'range', 'tuple', 'method', 'member', 'pw']);
function fullyResolved(n) { let ok = true; const w = m => { if (!m || typeof m !== 'object' || !ok) return; if (UNRESOLVED_T.has(m.t) || (m.t === 'fn' && !FN[m.n] && m.n !== 'zeta') || (m.t === 'fn' && XF[m.n]) || m.t === 'fref') ok = false; children(m).forEach(w); }; w(n); return ok; }
function rowExpr(res) {
  let node = res.kind === 'fndef' || res.kind === 'vardef' ? res.body : res.ast;
  if (!node || res.kind === 'reg') return null;
  if (node.t === 'cmp' && node.ops.length === 1 && node.ops[0] === '=') node = node.items[1];
  return node;
}
function symbolicOf(res, varDefs) {
  const node = rowExpr(res); if (!node || !hasSym(node)) return null;
  const t = symbolicTransform(node, null); if (!t || !fullyResolved(t.ast)) return null;
  const lx = E.cas.toLatex(t.ast); if (!lx) return null;
  return prettySum(lx) + (t.indefinite ? '+C' : '');
}
// exact form of a constant row: symbolic route first (checked numerically), then numeric recognition
function exactOf(res, varDefs, value) {
  const node = rowExpr(res);
  if (node) {
    try {
      const t = symbolicTransform(node, varDefs);
      if (t && fullyResolved(t.ast) && ![...freeVars(t.ast).vars].some(v => !CONSTS.has(v))) {
        S.x = S.y = NaN; const v2 = compile(t.ast)(S, []);
        if (num(v2) && Math.abs(v2 - value) <= 1e-9 * Math.max(1, Math.abs(value))) {
          const lx = E.cas.toLatex(t.ast);
          if (lx && !/\\(sum|int|lim)/.test(lx) && !/operatorname\{(cis|real|imag|arg|conj|phasor)/.test(lx)) { if (!/\\(sin|cos|tan|sec|csc|cot|arc|operatorname)/.test(lx)) return prettySum(lx); const en = E.cas.exactNumber(value); return prettySum(en || lx); }
        }
      }
    } catch (e) { }
  }
  return prettySum(E.cas.exactNumber(value));
}
// algebraic answer for an expression whose variables aren't defined (f(a+b) -> a²+2ab+b²)
function freeSymbolic(res, varDefs) {
  const node = rowExpr(res); if (!node) return null;
  const t = symbolicTransform(node, varDefs); if (!t || !fullyResolved(t.ast)) return null;
  let lx = E.cas.toLatex(t.ast); if (!lx) return null;
  try { const e = E.cas.expand(t.ast), le = e && E.cas.toLatex(e); if (le && le.length <= lx.length * 3 && !/\\frac\{[^}]*\}\{[^}]*[a-z]/.test(le)) lx = le; } catch (e) { }
  return prettySum(lx) + (t.indefinite ? '+C' : '');
}
// move a leading negative term behind the first positive one: -\frac{a}{4}+\frac{b}{4} -> \frac{b}{4}-\frac{a}{4}
function prettySum(lx) {
  if (!lx || lx[0] !== '-') return lx;
  const terms = []; let d = 0, start = 0;
  for (let i = 0; i < lx.length; i++) {
    const c = lx[i];
    if (c === '{' || c === '(' || c === '[') d++; else if (c === '}' || c === ')' || c === ']') d--;
    else if (lx.startsWith('\\left', i)) { d++; i += 4; } else if (lx.startsWith('\\right', i)) { d--; i += 5; }
    else if ((c === '+' || c === '-') && d === 0 && i > 0) { terms.push(lx.slice(start, i)); start = i; }
  }
  terms.push(lx.slice(start));
  const k = terms.findIndex(t => t[0] === '+'); if (k < 0) return lx;
  const pos = terms[k].slice(1); terms.splice(k, 1);
  return pos + terms.join('');
}
function pushPoints(res, base, items, v, node) {
  const pts = (isArr(v) ? v : [v]).filter(p => p instanceof Pt);
  const it = { ...base, type: 'points', pts };
  if (!isArr(v) && node.t === 'tuple') {
    const dragOf = n => { if (isNumLit(n)) return { lit: true }; if (n.t === 'var' && G[n.n] !== undefined) return { v: n.n }; return null; };
    it.dx = dragOf(node.items[0]); it.dy = dragOf(node.items[1]);
  }
  items.push(it); res.graph = true; res.point = true;
  if (node.t !== 'tuple' && !(isArr(v) && v.length > 1)) res.value = v;
}
function classifyTable(row, res, items, env) {
  const cols = res.cols;
  if (!cols.length || !cols[0].ast) return;
  const c0 = cols[0];
  let xs;
  if (c0.data) {
    if (c0.ast.n === 'x' || c0.ast.n === 'y' || RESERVED.has(c0.ast.n)) { const cells = row.cols[0].cells || []; let last = cells.length - 1; while (last >= 0 && !String(cells[last]).trim()) last--; xs = []; for (let k = 0; k <= last; k++) xs.push(evalCell(cells[k], env.fnNames, env.evalVar)); c0.values = xs; }
    else xs = G[c0.ast.n];
  }
  if (!isArr(xs)) return;
  for (let i = 1; i < cols.length; i++) {
    const c = cols[i]; if (!c.ast || c.error) continue;
    let ys;
    if (c.data) {
      if (RESERVED.has(c.ast.n)) { const cells = row.cols[i].cells || []; ys = cells.map(s => evalCell(s, env.fnNames, env.evalVar)); c.values = ys; }
      else ys = G[c.ast.n];
    } else {
      const m = env.missingIn(c.ast, new Set(c0.ast.n === 'x' ? ['x'] : []));
      if (m.miss.length || m.bad) { c.error = m.bad || `Try defining '${dispName(m.miss[0])}'`; continue; }
      try {
        const f = compile(c.ast);
        if (c0.ast.n === 'x') ys = xs.map(x => { S.x = x; const v = f(S, []); return num(v) ? v : NaN; });
        else { S.x = NaN; const v = f(S, []); ys = isArr(v) ? v : xs.map(() => v); }
      } catch (e) { c.error = e.message; continue; }
      c.values = ys;
    }
    if (!isArr(ys)) continue;
    const pts = []; for (let k = 0; k < Math.min(xs.length, ys.length); k++) pts.push(new Pt(xs[k], ys[k]));
    items.push({ row, id: row.id, col: i, type: 'tablecol', pts });
    res.graph = true;
  }
}

/* ======================= formatting ======================= */
function fmt(v, html = true) {
  if (v instanceof Pt) return `(${fmt(v.x, html)}, ${fmt(v.y, html)}${v.z !== undefined ? ', ' + fmt(v.z, html) : ''})`;
  if (isC(v)) { const re = v.re, im = v.im; const ims = Math.abs(im) === 1 ? '' : fmt(Math.abs(im), html); const ip = `${ims}<i>i</i>`.replace(/<\/?i>/g, html ? m => m : () => ''); if (Math.abs(re) < 1e-15) return (im < 0 ? '−' : '') + ip; return `${fmt(re, html)} ${im < 0 ? '−' : '+'} ${ip}`; }
  if (v instanceof Mat) return html ? `<span class="mat"><table>${v.rows.map(r => `<tr>${r.map(x => `<td>${fmt(x, html)}</td>`).join('')}</tr>`).join('')}</table></span>` : `[${v.rows.map(r => '[' + r.map(x => fmt(x, false)).join(', ') + ']').join(', ')}]`;
  if (v instanceof Vec) return `vector ${fmt(v.from, html)} → ${fmt(v.to, html)}`;
  if (v instanceof Xform) return 'linear transformation';
  if (isArr(v)) { const s = v.slice(0, 12).map(x => fmt(x, html)); return `[${s.join(', ')}${v.length > 12 ? ', …' : ''}]`; }
  if (v instanceof Dist) return v.kind + ' distribution';
  if (typeof v === 'boolean') return v ? 'true' : 'false';
  if (typeof v !== 'number') return 'undefined';
  if (Number.isNaN(v)) return 'undefined';
  if (!isFinite(v)) return v > 0 ? '∞' : '−∞';
  if (Math.abs(v) < 1e-15) return '0';
  const a = Math.abs(v);
  if (a >= 1e10 || a < 1e-6) { const [m, e] = v.toExponential(6).split('e'); const ms = (+m).toString().replace('-', '−'); return html ? `${ms}×10<sup>${(+e).toString().replace('-', '−')}</sup>` : `${ms}×10^${e}`; }
  return Number(v.toPrecision(10)).toString().replace('-', '−');
}

Object.assign(E, { cabs, carg, isC, PErr, Pt, Cx, Mat, Vec, Xform, Poly, Dist, subst, children, hasSym, G, UF, S, RESERVED, CONSTS, GREEK, FN, lex, parse, parseTokens, analyze, compile, D, freeVars, fmt, isNumLit, numLitVal, dispName, integrate });
root.GEngine = E;
if (typeof module !== 'undefined') module.exports = E;
})(typeof window !== 'undefined' ? window : globalThis);
