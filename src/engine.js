/* Graphing calculator math engine: LaTeX lexer, parser, symbolic derivatives,
   list-aware evaluator, numeric integration, statistics, distributions, regression. */
(function (root) {
'use strict';

class PErr extends Error {}
class Pt { constructor(x, y) { this.x = x; this.y = y; } }
class Poly { constructor(pts) { this.pts = pts; } }
class Dist { constructor(kind, p) { this.kind = kind; this.p = p; } }
const isArr = Array.isArray;

const E = { ANG: 1 };
const G = Object.create(null);      // global variable values
const UF = Object.create(null);     // compiled user functions (incl. derivatives f', f'')
let DEFS = Object.create(null);     // user function definitions {params, body, dcache}
const S = { x: 0, y: 0, t: 0, theta: 0, r: 0 };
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
  const aa = isArr(a), bb = isArr(b);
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
const ADD = (a, b) => num(a) && num(b) ? a + b : (a instanceof Pt && b instanceof Pt) ? new Pt(a.x + b.x, a.y + b.y) : NaN;
const SUB = (a, b) => num(a) && num(b) ? a - b : (a instanceof Pt && b instanceof Pt) ? new Pt(a.x - b.x, a.y - b.y) : NaN;
const MUL = (a, b) => num(a) && num(b) ? a * b : (num(a) && b instanceof Pt) ? new Pt(a * b.x, a * b.y) : (a instanceof Pt && num(b)) ? new Pt(a.x * b, a.y * b) : NaN;
const DIV = (a, b) => num(a) && num(b) ? a / b : (a instanceof Pt && num(b)) ? new Pt(a.x / b, a.y / b) : NaN;
const POW = (a, b) => num(a) && num(b) ? pw(a, b) : NaN;
const NEG = a => num(a) ? -a : a instanceof Pt ? new Pt(-a.x, -a.y) : NaN;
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
        case 'cdot': case 'times': case 'ast': push(op('*')); break;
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
          if (FN[n] || n === 'pdf' || n === 'cdf') { const t = { type: 'fn', v: n }; ws(); if (s[i] === '_' && n === 'log') { i++; t.base = lex(readArg()); } push(t); }
          else if (n.length === 1) push(subPrimes({ type: 'id', v: n }));
          else throw new PErr(`'${n}' is not a function`);
          break;
        }
        case 'int': { const l = limits(); if (l.lo === undefined || l.hi === undefined) throw new PErr('Integrals need lower and upper bounds'); push({ type: 'int', lo: lex(l.lo), hi: lex(l.hi) }); break; }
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
      if (isOp('*') || isOp('/')) { const o = next().v; need(); a = { t: 'bin', op: o, a, b: unary() }; }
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
    if (t.type === 'ddx') return { t: 'deriv', v: t.v, a: argChain() };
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
      return { t: 'integral', v, lo: sub(t.lo), hi: sub(t.hi), body };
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
      return wrapPow({ t: 'fn', n, args: A, paren }, pow);
    }
    // identifier
    if (t.v === 'pdf' || t.v === 'cdf') throw new PErr(`Use ${t.v} as a method, like normaldist().${t.v}(x)`);
    if (userFns.has(t.v) && isOp('(')) { next(); return { t: 'call', n: t.v, args: args(), primes: t.primes || 0 }; }
    if (t.primes) throw new PErr(`'${t.v}' isn’t a function, so it can’t have a prime`);
    return { t: 'var', n: t.v };
  }
  const wrapPow = (n, pow) => pow ? { t: 'bin', op: '^', a: n, b: pow } : n;
  if (!T.length) return null;
  const r = cmp();
  if (p < T.length) { const t = T[p]; throw new PErr(t.type === 'op' ? `Unexpected '${t.v === 'absR' ? '|' : t.v}'` : 'Unexpected input'); }
  return r;
}
function parse(latex, userFns = new Set()) { return parseTokens(lex(latex), userFns); }

/* ======================= AST utilities ======================= */
function children(n) {
  const c = [];
  for (const k of ['a', 'a2', 'b', 'i', 'lo', 'hi', 'body', 'def']) if (n[k] && typeof n[k] === 'object') c.push(n[k]);
  if (n.args) c.push(...n.args); if (n.items) c.push(...n.items);
  if (n.cases) for (const k of n.cases) { c.push(k.c); if (k.v) c.push(k.v); }
  return c;
}
function freeVars(n, bound = new Set(), out = { vars: new Set(), calls: new Set() }) {
  if (!n) return out;
  if (n.t === 'var') { if (!bound.has(n.n)) out.vars.add(n.n); return out; }
  if (n.t === 'call') { out.calls.add(n.n); }
  if (n.t === 'sum' || n.t === 'integral') {
    freeVars(n.lo, bound, out); freeVars(n.hi, bound, out);
    const b2 = new Set(bound); b2.add(n.v); freeVars(n.body, b2, out); return out;
  }
  if (n.t === 'deriv') { if (!bound.has(n.v)) out.vars.add(n.v); }
  for (const c of children(n)) freeVars(c, bound, out);
  return out;
}
function hasVar(n, v) { return freeVars(n).vars.has(v) || [...freeVars(n).calls].some(c => DEFS[c] && freeVars(DEFS[c].body, new Set(DEFS[c].params)).vars.has(v)); }
function clone(n) { return JSON.parse(JSON.stringify(n)); }
function subst(n, map) { // map: name -> AST
  if (!n || typeof n !== 'object') return n;
  if (n.t === 'var') return map.has(n.n) ? clone(map.get(n.n)) : n;
  const o = { ...n };
  if (n.t === 'sum' || n.t === 'integral') {
    o.lo = subst(n.lo, map); o.hi = subst(n.hi, map);
    const m2 = new Map(map); m2.delete(n.v); o.body = subst(n.body, m2); return o;
  }
  for (const k of ['a', 'a2', 'b', 'i', 'def']) if (n[k]) o[k] = subst(n[k], map);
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
    case 'deriv': return d(D(n.a, n.v, depth + 1));
    case 'sum': if (n.v !== v && !hasVar(n.lo, v) && !hasVar(n.hi, v)) return { ...n, body: d(n.body) }; break;
    case 'integral': {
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
function derivBody(name, k) {
  const def = DEFS[name]; if (!def) return null;
  def.dcache = def.dcache || [def.body];
  for (let i = def.dcache.length; i <= k; i++) def.dcache[i] = D(def.dcache[i - 1], def.params[0]);
  return def.dcache[k];
}

/* ======================= compiler ======================= */
const GL_X = [-0.9739065285171717, -0.8650633666889845, -0.6794095682990244, -0.4333953941292472, -0.1488743389816312, 0.1488743389816312, 0.4333953941292472, 0.6794095682990244, 0.8650633666889845, 0.9739065285171717];
const GL_W = [0.0666713443086881, 0.1494513491505806, 0.2190863625159820, 0.2692667193099963, 0.2955242247147529, 0.2955242247147529, 0.2692667193099963, 0.2190863625159820, 0.1494513491505806, 0.0666713443086881];
function integrate(f, a, b) {
  if (a === b) return 0;
  if (a > b) return -integrate(f, b, a);
  if (!isFinite(a) || !isFinite(b)) {
    if (a === -Infinity && b === Infinity) return integrate(t => { const x = t / (1 - t * t); return f(x) * (1 + t * t) / ((1 - t * t) ** 2); }, -1 + 1e-9, 1 - 1e-9);
    if (b === Infinity) return integrate(t => { const x = a + t / (1 - t); return f(x) / ((1 - t) ** 2); }, 0, 1 - 1e-9);
    if (a === -Infinity) return integrate(t => { const x = b - t / (1 - t); return f(x) / ((1 - t) ** 2); }, 0, 1 - 1e-9);
    return NaN;
  }
  const m = 12, h = (b - a) / m; let s = 0;
  for (let k = 0; k < m; k++) { const c = a + (k + 0.5) * h; for (let j = 0; j < 10; j++) { const v = f(c + 0.5 * h * GL_X[j]); s += GL_W[j] * v; } }
  return s * h / 2;
}
const mkCtx = () => ({ P: new Map(), n: 0 });
const bind = (ctx, v) => { const c = { P: new Map(ctx.P), n: ctx.n + 1 }; c.P.set(v, ctx.n); return [c, ctx.n]; };
function compile(n, ctx = mkCtx()) {
  switch (n.t) {
    case 'num': { const v = n.v; return () => v; }
    case 'angk': return () => E.ANG;
    case 'var': {
      const nm = n.n;
      if (ctx.P.has(nm)) { const i = ctx.P.get(nm); return (S, A) => A[i]; }
      switch (nm) {
        case 'x': return S => S.x; case 'y': return S => S.y; case 't': return S => S.t; case 'theta': return S => S.theta; case 'r': return S => S.r;
        case 'pi': return () => Math.PI; case 'e': return () => Math.E; case 'tau': return () => 2 * Math.PI;
      }
      return () => { const v = G[nm]; return v === undefined ? NaN : v; };
    }
    case 'group': return compile(n.a, ctx);
    case 'neg': { const a = compile(n.a, ctx); return (S, A) => { const v = a(S, A); return typeof v === 'number' ? -v : bc1g(NEG, v); }; }
    case 'abs': { const a = compile(n.a, ctx); return (S, A) => { const v = a(S, A); return typeof v === 'number' ? Math.abs(v) : bc1(Math.abs, v); }; }
    case 'fact': { const a = compile(n.a, ctx); return (S, A) => bc1(v => gamma(v + 1), a(S, A)); }
    case 'bin': {
      const a = compile(n.a, ctx), b = compile(n.b, ctx);
      switch (n.op) {
        case '+': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x + y : bc2(ADD, x, y); };
        case '-': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x - y : bc2(SUB, x, y); };
        case '*': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x * y : bc2(MUL, x, y); };
        case '/': return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? x / y : bc2(DIV, x, y); };
        case '^':
          if (n.b.t === 'num' && n.b.v === 2) return (S, A) => { const x = a(S, A); return typeof x === 'number' ? x * x : bc2(POW, x, 2); };
          return (S, A) => { const x = a(S, A), y = b(S, A); return typeof x === 'number' && typeof y === 'number' ? pw(x, y) : bc2(POW, x, y); };
      }
      break;
    }
    case 'fn': {
      const F = FN[n.n], as = n.args.map(c => compile(c, ctx));
      if (F.kind === 's') {
        const f = F.f;
        if (as.length === 1) { const a0 = as[0]; return (S, A) => { const v = a0(S, A); return typeof v === 'number' ? f(v) : bc1(f, v); }; }
        return (S, A) => bcN(f, as.map(c => c(S, A)));
      }
      const f = F.f; return (S, A) => f(...as.map(c => c(S, A)));
    }
    case 'call': {
      const key = n.n + "'".repeat(n.primes || 0), as = n.args.map(c => compile(c, ctx));
      return (S, A) => { const f = UF[key]; if (!f) return NaN; return f(S, as.map(c => c(S, A))); };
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
      if (n.items.length !== 2) throw new PErr('Points need exactly two coordinates');
      const fx = compile(n.items[0], ctx), fy = compile(n.items[1], ctx);
      return (S, A) => { const x = fx(S, A), y = fy(S, A); return typeof x === 'number' && typeof y === 'number' ? new Pt(x, y) : bc2((p, q) => new Pt(p, q), x, y); };
    }
    case 'list': {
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
      const dn = D(n.a, n.v);
      return compile(dn, ctx);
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
      const lo = compile(n.lo, ctx), hi = compile(n.hi, ctx), [c2, idx] = bind(ctx, n.v), body = compile(n.body, c2);
      return (S, A) => {
        const L = lo(S, A), H = hi(S, A), A2 = A ? A.slice() : [];
        return bc2((l, h) => integrate(t => { A2[idx] = t; const v = body(S, A2); return typeof v === 'number' ? v : NaN; }, l, h), L, H);
      };
    }
    case 'sum': {
      const lo = compile(n.lo, ctx), hi = compile(n.hi, ctx), [c2, idx] = bind(ctx, n.v), body = compile(n.body, c2), prod = n.prod;
      return (S, A) => {
        const L = lo(S, A), H = hi(S, A), A2 = A ? A.slice() : [];
        return bc2((l, h) => {
          l = Math.round(l); h = Math.round(h); if (!isFinite(l) || !isFinite(h)) return NaN;
          if (h - l > 1e6) return NaN;
          let s = prod ? 1 : 0;
          for (let k = l; k <= h; k++) { A2[idx] = k; const v = body(S, A2); if (prod) s *= v; else s += v; }
          return s;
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

function analyze(rows) {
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
        if (ok && T[k] && T[k].v === ')' && T[k + 1] && T[k + 1].type === 'op' && T[k + 1].v === '=' && !RESERVED.has(T[0].v) && !CONSTS.has(T[0].v) && !T[0].primes) fnNames.add(T[0].v);
      }
    } catch (e) { res.error = e.message; }
  }
  // ---------- parse ----------
  for (const row of exprRows) { const res = R(row.id); if (res.error || res.empty) continue; try { res.ast = parseTokens(res.tokens, fnNames); if (!res.ast) res.empty = true; } catch (e) { res.error = e.message; } }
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
        if (FN[L.n]) { res.error = `'${L.n}' is a built-in function`; continue; }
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
  for (const n of varDefs.keys()) evalVar(n);
  for (const row of exprRows) { const res = R(row.id); if (res.kind === 'reg' && !res.done && !res.error) runRegression(res); }
  // ---------- compile user functions ----------
  for (const [name, id] of fnDefs) {
    const res = R(id);
    const m = missingIn(res.body, new Set(res.params));
    if (!setMissing(res, m)) { fnDefs.delete(name); continue; }
    try { UF[name] = mkUF(res.body, res.params); }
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
  // ---------- classify ----------
  for (const row of exprRows) {
    const res = R(row.id);
    if (res.error || res.empty) continue;
    try { classify(row, res, items, { varDefs, setMissing, missingIn, evalVar }); }
    catch (e) { res.error = e instanceof PErr ? e.message : String(e.message || e); }
  }
  for (const row of rows) if (row.type === 'table') {
    try { classifyTable(row, R(row.id), items, { varDefs, setMissing, missingIn, fnNames, evalVar }); }
    catch (e) { R(row.id).error = e.message; }
  }
  return { results, items };
}
function mkUF(body, params) {
  const ctx = mkCtx(); params.forEach((p, i) => ctx.P.set(p, i)); ctx.n = params.length;
  const f = compile(body, ctx); let depth = 0;
  return (S, A) => { if (++depth > 2000) { depth--; return NaN; } try { return f(S, A); } finally { depth--; } };
}
function evalCell(text, fnNames, evalVar) {
  const s = String(text).trim(); if (!s) return NaN;
  try {
    const a = parseTokens(lex(s), fnNames); if (!a) return NaN;
    for (const v of freeVars(a).vars) evalVar(v);
    S.x = S.y = NaN; const v = compile(a)(S, []); return num(v) ? v : NaN;
  } catch (e) { return NaN; }
}

const used = n => new Set([...freeVars(n).vars].filter(v => RESERVED.has(v)));
const onlyUses = (n, allowed) => { for (const v of used(n)) if (!allowed.includes(v)) return false; return true; };
function splitList(f, probes) { // f returns value; returns array of scalar functions
  let len = 0;
  for (const pr of probes) { try { const v = f(pr); if (isArr(v)) len = Math.max(len, v.length); } catch (e) { } }
  if (!len) return [x => { const v = f(x); return typeof v === 'number' ? v : NaN; }];
  const out = [];
  for (let i = 0; i < Math.min(len, 100); i++) out.push(x => { const v = f(x); return isArr(v) ? (num(v[i]) ? v[i] : NaN) : (num(v) ? v : NaN); });
  return out;
}
function classify(row, res, items, env) {
  const a = res.ast, base = { row, id: row.id };
  const ALL = new Set(['x', 'y', 'r', 'theta']);
  const mkF = (node, vname) => { const f = compile(node); return u => { S[vname] = u; return f(S, []); }; };
  const pushFx = (type, f, op, extra = {}) => { const fs = splitList(f, [0.123, 1.234, -2.71]); fs.forEach((g, i) => items.push({ ...base, type, f: g, op, sub: i, ...extra })); res.graph = true; };
  if (res.kind === 'vardef') {
    const Rr = res.body, v = G[res.name];
    if (isNumLit(Rr) && typeof v === 'number') { res.slider = { name: res.name, value: numLitVal(Rr), lit: Rr.t === 'num' ? Rr.s : '-' + Rr.a.s }; return; }
    if (v instanceof Pt || (isArr(v) && v.length && v[0] instanceof Pt)) { pushPoints(res, base, items, v, Rr); return; }
    if (v instanceof Poly || (isArr(v) && v[0] instanceof Poly)) { items.push({ ...base, type: 'poly', polys: isArr(v) ? v : [v] }); res.graph = true; return; }
    res.value = v; return;
  }
  if (res.kind === 'fndef') {
    const f = UF[res.name]; if (!f) return; const p = res.params;
    if (p.length === 1 && p[0] === 'x') pushFx('fx', x => f(S, [x]), '=');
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
  if (!env.setMissing(res, env.missingIn(a, new Set(['x'])))) return;
  if (used(a).has('x')) return pushFx('fx', mkF(a, 'x'), '=');
  S.x = S.y = NaN;
  const v = compile(a)(S, []);
  if (v instanceof Pt || (isArr(v) && v.length && v[0] instanceof Pt)) { pushPoints(res, base, items, v, a); return; }
  if (v instanceof Poly || (isArr(v) && v.length && v[0] instanceof Poly)) { items.push({ ...base, type: 'poly', polys: isArr(v) ? v : [v] }); res.graph = true; return; }
  if (v instanceof Dist) { const d = v; items.push({ ...base, type: 'fx', op: '=', f: x => distPdf(d, d.kind === 'binomial' || d.kind === 'poisson' ? Math.round(x) : x), sub: 0 }); res.graph = true; return; }
  res.value = v;
}
function pushPoints(res, base, items, v, node) {
  const pts = (isArr(v) ? v : [v]).filter(p => p instanceof Pt);
  const it = { ...base, type: 'points', pts };
  if (!isArr(v) && node.t === 'tuple') {
    const dragOf = n => { if (isNumLit(n)) return { lit: true }; if (n.t === 'var' && G[n.n] !== undefined) return { v: n.n }; return null; };
    it.dx = dragOf(node.items[0]); it.dy = dragOf(node.items[1]);
  }
  items.push(it); res.graph = true; res.point = true;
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
  if (v instanceof Pt) return `(${fmt(v.x, html)}, ${fmt(v.y, html)})`;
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

Object.assign(E, { PErr, Pt, Poly, Dist, G, UF, S, RESERVED, CONSTS, GREEK, FN, lex, parse, parseTokens, analyze, compile, D, freeVars, fmt, isNumLit, numLitVal, dispName, integrate });
root.GEngine = E;
if (typeof module !== 'undefined') module.exports = E;
})(typeof window !== 'undefined' ? window : globalThis);
