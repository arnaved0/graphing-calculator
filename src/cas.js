/* Computer algebra for the graphing calculator: canonical simplification with exact
   rationals, expand/factor, k-th derivatives, symbolic antiderivatives, exact-number
   recognition and LaTeX output for MathQuill. Works on GEngine ASTs. */
(function (root) {
'use strict';
const GE = root.GEngine || (typeof require !== 'undefined' ? require('./engine.js') : null);

/* ======================= internal form =======================
   N {p,q} exact rational · F {v} float · S {n} symbol · A {t} sum · M {t} product
   P {b,e} power · Fn {n,a,user,primes} function · R {ast} opaque engine node      */
function igcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
function Fl(v) { if (Number.isSafeInteger(v)) return { k: 'N', p: v, q: 1 }; return { k: 'F', v }; }
function N(p, q = 1) {
  if (!Number.isFinite(p) || !Number.isFinite(q)) return Fl(p / q);
  if (!Number.isInteger(p) || !Number.isInteger(q)) return Fl(p / q);
  if (q === 0) return Fl(p / q);
  if (q < 0) { p = -p; q = -q; }
  const g = igcd(p, q) || 1; p /= g; q /= g;
  if (!Number.isSafeInteger(p) || !Number.isSafeInteger(q)) return Fl(p / q);
  return { k: 'N', p, q };
}
const ZERO = N(0), ONE = N(1), NEG1 = N(-1), HALF = N(1, 2);
const isNum = e => e.k === 'N' || e.k === 'F';
const val = e => e.k === 'N' ? e.p / e.q : e.v;
const isZero = e => (e.k === 'N' && e.p === 0) || (e.k === 'F' && e.v === 0);
const isOne = e => e.k === 'N' && e.p === 1 && e.q === 1;
const isInt = e => e.k === 'N' && e.q === 1;
function nAdd(a, b) { if (a.k === 'N' && b.k === 'N') return N(a.p * b.q + b.p * a.q, a.q * b.q); return Fl(val(a) + val(b)); }
function nMul(a, b) { if (a.k === 'N' && b.k === 'N') return N(a.p * b.p, a.q * b.q); return Fl(val(a) * val(b)); }
function nNeg(a) { return a.k === 'N' ? N(-a.p, a.q) : Fl(-a.v); }
function nInv(a) { return a.k === 'N' ? N(a.q, a.p) : Fl(1 / a.v); }
function nPowInt(a, n) {
  if (a.k === 'F') return Fl(Math.pow(a.v, n));
  const a0 = a, n0 = n;
  if (n < 0) { if (a.p === 0) return Fl(Infinity); a = nInv(a); n = -n; }
  let r = ONE, b = a;
  while (n) {
    if (n & 1) r = nMul(r, b);
    n >>= 1; if (n) b = nMul(b, b);
    if (r.k === 'F' || b.k === 'F') return Fl(Math.pow(val(a0), n0));
  }
  return r;
}
const S = n => ({ k: 'S', n });
const mkA = t => ({ k: 'A', t });
const mkM = t => ({ k: 'M', t });
const mkP = (b, e) => ({ k: 'P', b, e });
const mkFn = (n, a, x = {}) => ({ k: 'Fn', n, a, ...x });
const R = ast => ({ k: 'R', ast });

function key(e) {
  if (e._k !== undefined) return e._k;
  let s;
  switch (e.k) {
    case 'N': s = e.q === 1 ? String(e.p) : e.p + '/' + e.q; break;
    case 'F': s = 'f' + e.v; break;
    case 'S': s = '$' + e.n; break;
    case 'A': s = '+(' + e.t.map(key).join(',') + ')'; break;
    case 'M': s = '*(' + e.t.map(key).join(',') + ')'; break;
    case 'P': s = '^(' + key(e.b) + ',' + key(e.e) + ')'; break;
    case 'Fn': s = (e.user ? 'u:' : '') + e.n + "'".repeat(e.primes || 0) + '(' + e.a.map(key).join(',') + ')'; break;
    case 'R': s = 'R' + JSON.stringify(e.ast); break;
    default: s = '?';
  }
  Object.defineProperty(e, '_k', { value: s, enumerable: false });
  return s;
}
const done = e => { Object.defineProperty(e, '_s', { value: true, enumerable: false, configurable: true }); return e; };

/* ======================= AST <-> internal ======================= */
function numFromAst(n) {
  if (n.v === Infinity || n.v === -Infinity || Number.isNaN(n.v)) return R(n);
  const s = n.s;
  if (typeof s === 'string' && /^\d+(\.\d+)?$/.test(s)) {
    const [a, b = ''] = s.split('.');
    if (a.length + b.length <= 15) return N(parseInt(a + b, 10), Math.pow(10, b.length));
  }
  return Fl(n.v);
}
function fromAst(a) {
  if (!a || typeof a !== 'object') return R(a);
  switch (a.t) {
    case 'num': return numFromAst(a);
    case 'var':
      if (a.n === 'tau') return mkM([N(2), S('pi')]);
      return S(a.n);
    case 'group': return fromAst(a.a);
    case 'neg': return mkM([NEG1, fromAst(a.a)]);
    case 'abs': return mkFn('abs', [fromAst(a.a)]);
    case 'fact': return mkFn('fact', [fromAst(a.a)]);
    case 'angk': { const ang = GE ? GE.ANG : 1; return ang === 1 ? ONE : mkM([N(1, 180), S('pi')]); }
    case 'bin': {
      const x = fromAst(a.a), y = fromAst(a.b);
      switch (a.op) {
        case '+': return mkA([...(x.k === 'A' ? x.t : [x]), ...(y.k === 'A' ? y.t : [y])]);
        case '-': return mkA([...(x.k === 'A' ? x.t : [x]), mkM([NEG1, y])]);
        case '*': return mkM([...(x.k === 'M' ? x.t : [x]), ...(y.k === 'M' ? y.t : [y])]);
        case '/': return mkM([x, mkP(y, NEG1)]);
        case '^': return mkP(x, y);
      }
      return R(a);
    }
    case 'fn':
      if (!a.args || !a.args.length) return R(a);
      return mkFn(a.n, a.args.map(fromAst));
    case 'call': return mkFn(a.n, (a.args || []).map(fromAst), { user: true, primes: a.primes || 0, ast: a.ord ? a : undefined });
    case 'deriv': {
      let k = 1;
      if (a.ord) { if (a.ord.t !== 'num' || !Number.isInteger(a.ord.v) || a.ord.v < 0 || a.ord.v > 40) return R(a); k = a.ord.v; }
      let b = a.a;
      for (let i = 0; i < k; i++) b = toAst(simp(fromAst(GE.D(b, a.v))));
      return fromAst(b);
    }
    case 'integral': {
      if (a.lo || a.hi) return R(a);
      const r = integ(fromAst(a.body), a.v);
      return r || R(a);
    }
    default: return R(a);
  }
}
function astNum(v) { return { t: 'num', v, s: String(v) }; }
function toAst(e) {
  switch (e.k) {
    case 'N': {
      const p = Math.abs(e.p);
      const base = e.q === 1 ? astNum(p) : { t: 'bin', op: '/', a: astNum(p), b: astNum(e.q) };
      return e.p < 0 ? { t: 'neg', a: base } : base;
    }
    case 'F': return e.v < 0 ? { t: 'neg', a: astNum(-e.v) } : astNum(e.v);
    case 'S': return { t: 'var', n: e.n };
    case 'A': {
      let out = null;
      for (const t of e.t) {
        if (!out) { out = toAst(t); continue; }
        if (isNegTerm(t)) out = { t: 'bin', op: '-', a: out, b: toAst(negTerm(t)) };
        else out = { t: 'bin', op: '+', a: out, b: toAst(t) };
      }
      return out || astNum(0);
    }
    case 'M': {
      let c = ONE; const num = [], den = [];
      for (const f of e.t) {
        if (isNum(f)) { c = nMul(c, f); continue; }
        if (f.k === 'P' && isNum(f.e) && val(f.e) < 0) den.push(isNum(f.e) && isOne(nNeg(f.e)) ? f.b : mkP(f.b, nNeg(f.e)));
        else num.push(f);
      }
      const neg = val(c) < 0; c = neg ? nNeg(c) : c;
      const prod = list => list.reduce((acc, f) => acc ? { t: 'bin', op: '*', a: acc, b: wrapAst(f) } : wrapAst(f), null);
      let top, bot = null;
      if (c.k === 'N') {
        const tn = c.p !== 1 ? [N(c.p)] : [], bn = c.q !== 1 ? [N(c.q)] : [];
        top = prod([...tn, ...num]) || astNum(1); if (bn.length || den.length) bot = prod([...bn, ...den]);
      } else { top = prod([c, ...num]) || astNum(1); if (den.length) bot = prod(den); }
      let r = bot ? { t: 'bin', op: '/', a: top, b: bot } : top;
      return neg ? { t: 'neg', a: r } : r;
    }
    case 'P': {
      if (e.e.k === 'N' && e.e.p === 1 && e.e.q === 2) return { t: 'fn', n: 'sqrt', args: [toAst(e.b)], paren: true };
      if (e.e.k === 'N' && e.e.p === 1 && e.e.q > 2) return { t: 'fn', n: 'nthroot', args: [toAst(e.b), astNum(e.e.q)], paren: true };
      if (isNum(e.e) && val(e.e) < 0) return toAst(mkM([ONE, e]));
      return { t: 'bin', op: '^', a: wrapAst(e.b), b: toAst(e.e) };
    }
    case 'Fn': {
      if (e.user) return e.ast ? e.ast : { t: 'call', n: e.n, args: e.a.map(toAst), primes: e.primes || 0 };
      if (e.n === 'abs') return { t: 'abs', a: toAst(e.a[0]) };
      if (e.n === 'fact') return { t: 'fact', a: wrapAst(e.a[0]) };
      return { t: 'fn', n: e.n, args: e.a.map(toAst), paren: true };
    }
    case 'R': return e.ast;
  }
  return astNum(NaN);
}
function wrapAst(e) { const a = toAst(e); return (a.t === 'bin' || a.t === 'neg') ? { t: 'group', a } : a; }

/* ======================= dependence ======================= */
function dep(e, v) {
  switch (e.k) {
    case 'N': case 'F': return false;
    case 'S': return e.n === v;
    case 'A': case 'M': return e.t.some(x => dep(x, v));
    case 'P': return dep(e.b, v) || dep(e.e, v);
    case 'Fn': return e.a.some(x => dep(x, v)) || (e.ast ? astDep(e.ast, v) : false);
    case 'R': return astDep(e.ast, v);
  }
  return true;
}
function astDep(ast, v) { try { return GE.freeVars(ast).vars.has(v); } catch (err) { return true; } }

/* ======================= simplification ======================= */
const isS = (e, n) => e.k === 'S' && e.n === n;
function simp(e) {
  if (e._s) return e;
  let r;
  switch (e.k) {
    case 'N': case 'F': case 'S': r = e; break;
    case 'A': r = simpAdd(e.t.map(simp)); break;
    case 'M': r = simpMul(e.t.map(simp)); break;
    case 'P': r = simpPow(simp(e.b), simp(e.e)); break;
    case 'Fn': r = simpFn(e, e.a.map(simp)); break;
    case 'R': r = e; break;
    default: r = e;
  }
  return r._s ? r : done(r);
}
function splitCoef(t) {
  if (isNum(t)) return [t, null];
  if (t.k === 'M' && isNum(t.t[0])) return [t.t[0], t.t.length === 2 ? t.t[1] : done(mkM(t.t.slice(1)))];
  return [ONE, t];
}
function withCoef(c, rest) {
  if (!rest) return c;
  if (isOne(c)) return rest;
  if (isZero(c)) return ZERO;
  return done(mkM(rest.k === 'M' ? [c, ...rest.t] : [c, rest]));
}
function degreeOf(t) {
  const [, rest] = splitCoef(t); if (!rest) return -1;
  const fs = rest.k === 'M' ? rest.t : [rest]; let d = 0;
  for (const f of fs) {
    if (f.k === 'S' && f.n !== 'pi' && f.n !== 'e') d += 1;
    else if (f.k === 'P' && f.b.k === 'S' && f.b.n !== 'pi' && f.b.n !== 'e' && isNum(f.e)) d += val(f.e);
  }
  return d;
}
function distributeTerm(t, out, depth) {
  if (t.k === 'A') { for (const u of t.t) distributeTerm(u, out, depth); return; }
  if (t.k === 'M' && depth < 3) {
    const idx = t.t.findIndex(f => f.k === 'A');
    if (idx >= 0 && t.t.filter(f => f.k === 'A').length === 1 && t.t[idx].t.length <= 64) {
      const others = t.t.filter((_, j) => j !== idx);
      for (const u of t.t[idx].t) distributeTerm(simpMul([...others, u]), out, depth + 1);
      return;
    }
  }
  out.push(t);
}
function simpAdd(list) {
  const terms = [];
  for (const t of list) distributeTerm(t, terms, 0);
  let c = ZERO; const map = new Map();
  for (const t of terms) {
    if (isNum(t)) { c = nAdd(c, t); continue; }
    const [co, rest] = splitCoef(t), k = key(rest), ex = map.get(k);
    if (ex) ex.c = nAdd(ex.c, co); else map.set(k, { c: co, rest });
  }
  // sin²u + cos²u = 1 (same coefficient and cofactor)
  for (const [k, ent] of map) {
    if (!ent || isZero(ent.c)) continue;
    const fs = ent.rest.k === 'M' ? ent.rest.t : [ent.rest];
    const i = fs.findIndex(f => f.k === 'P' && f.b.k === 'Fn' && f.b.n === 'sin' && !f.b.user && isNum(f.e) && val(f.e) === 2);
    if (i < 0) continue;
    const cosSq = simpPow(simpFn(mkFn('cos', f2(fs[i].b.a)), fs[i].b.a), N(2));
    const others = fs.filter((_, j) => j !== i);
    const alt = simpMul([...others, cosSq]);
    const ak = key(splitCoef(alt)[1] || alt), other = map.get(ak);
    if (other && !isZero(other.c) && key(other.c) === key(ent.c)) {
      const co = ent.c; map.delete(k); map.delete(ak);
      const rest = others.length ? simpMul(others) : ONE;
      if (isNum(rest)) c = nAdd(c, nMul(co, rest));
      else { const [c2, r2] = splitCoef(rest); const kk = key(r2); const ex = map.get(kk); const cc = nMul(co, c2); if (ex) ex.c = nAdd(ex.c, cc); else map.set(kk, { c: cc, rest: r2 }); }
    }
  }
  const out = [];
  for (const ent of map.values()) if (!isZero(ent.c)) out.push(withCoef(ent.c, ent.rest));
  out.sort((a, b) => { const da = degreeOf(a), db = degreeOf(b); if (da !== db) return db - da; const ka = key(splitCoef(a)[1] || a), kb = key(splitCoef(b)[1] || b); return ka < kb ? -1 : ka > kb ? 1 : 0; });
  if (!isZero(c) || !out.length) out.push(c);
  if (out.length === 1) return out[0];
  return done(mkA(out));
}
function f2(a) { return a; }
function rank(f) {
  if (isNum(f)) return 0;
  const b = f.k === 'P' ? f.b : f;
  if (b.k === 'S') return b.n === 'e' ? 3 : b.n === 'pi' ? 1 : 2;
  if (b.k === 'N') return 1;
  if (b.k === 'Fn') return 4;
  if (b.k === 'A') return 5;
  return 6;
}
function cmpFactor(a, b) { const ra = rank(a), rb = rank(b); if (ra !== rb) return ra - rb; const ka = key(a.k === 'P' ? a.b : a), kb = key(b.k === 'P' ? b.b : b); return ka < kb ? -1 : ka > kb ? 1 : 0; }
function simpMul(list, depth = 0) {
  const fac = [];
  for (const f of list) { if (f.k === 'M') fac.push(...f.t); else fac.push(f); }
  let c = ONE; const groups = new Map();
  for (const f of fac) {
    if (isNum(f)) { c = nMul(c, f); continue; }
    let base = f, ex = ONE; if (f.k === 'P') { base = f.b; ex = f.e; }
    const k = key(base), g = groups.get(k);
    if (g) g.ex.push(ex); else groups.set(k, { base, ex: [ex] });
  }
  if (isZero(c)) return ZERO;
  const out = [];
  for (const g of groups.values()) {
    const ex = g.ex.length === 1 ? g.ex[0] : simpAdd(g.ex);
    const p = simpPow(g.base, ex);
    if (isNum(p)) c = nMul(c, p);
    else if (p.k === 'M') { for (const q of p.t) { if (isNum(q)) c = nMul(c, q); else out.push(q); } }
    else out.push(p);
  }
  if (isZero(c)) return ZERO;
  if (depth < 4) {
    const seen = new Set(); let dup = false;
    for (const f of out) { const k = key(f.k === 'P' ? f.b : f); if (seen.has(k)) { dup = true; break; } seen.add(k); }
    if (dup) return simpMul([c, ...out], depth + 1);
  }
  out.sort(cmpFactor);
  if (!out.length) return c;
  if (out.length === 1 && out[0].k === 'A' && !isOne(c)) return simpAdd(out[0].t.map(t => simpMul([c, t])));
  if (isOne(c) && out.length === 1) return out[0];
  return done(mkM(isOne(c) ? out : [c, ...out]));
}
function factorInt(n) { // n positive safe int ≤ ~1e15
  const f = new Map();
  for (const p of [2, 3]) while (n % p === 0) { f.set(p, (f.get(p) || 0) + 1); n /= p; }
  for (let p = 5; p * p <= n && p < 2e6; p += 6) {
    for (const q of [p, p + 2]) while (n % q === 0) { f.set(q, (f.get(q) || 0) + 1); n /= q; }
  }
  if (n > 1) f.set(n, (f.get(n) || 0) + 1);
  return f;
}
function rootSplit(n, q) { // n = out^q * rest, rest^(1/q) reduced; returns {out, rest, q}
  if (n > 1e15) return null;
  const f = factorInt(n); let out = 1, rest = 1; const rem = [];
  for (const [p, a] of f) { out *= Math.pow(p, Math.floor(a / q)); const r = a % q; if (r) rem.push([p, r]); }
  let g = q; for (const [, r] of rem) g = igcd(g, r);
  for (const [p, r] of rem) rest *= Math.pow(p, r / g);
  return { out, rest, q: q / g };
}
function ratPow(b, e) { // b,e exact N; returns internal or null
  if (e.q === 1) { if (Math.abs(e.p) > 400) return Fl(Math.pow(val(b), e.p)); return nPowInt(b, e.p); }
  if (e.q > 64) return null;
  const q = e.q, m = Math.floor(e.p / q), s = e.p - m * q;
  if (b.p < 0 && q % 2 === 0) return null;
  const sign = b.p < 0 ? -1 : 1, n = Math.abs(b.p), d = b.q;
  const rad = Math.pow(n, s) * Math.pow(d, (q - 1) * s);
  if (!Number.isSafeInteger(rad)) return null;
  const rs = rootSplit(rad, q); if (!rs) return null;
  let coef = N(rs.out * (sign < 0 && s % 2 ? -1 : 1), Math.pow(d, s));
  coef = nMul(coef, nPowInt(b, m));
  if (coef.k === 'F') return null;
  if (rs.rest === 1) return coef;
  const pf = done(mkP(N(rs.rest), N(1, rs.q)));
  return isOne(coef) ? pf : done(mkM([coef, pf]));
}
function simpPow(b, e) {
  if (isZero(e)) return ONE;
  if (isOne(e)) return b;
  if (isNum(b) && isOne(b)) return ONE;
  if (isNum(b) && isZero(b) && isNum(e) && val(e) > 0) return ZERO;
  if (isNum(b) && isNum(e)) {
    if (b.k === 'N' && e.k === 'N') { const r = ratPow(b, e); if (r) return r; return done(mkP(b, e)); }
    const v = Math.pow(val(b), val(e)); return Number.isFinite(v) ? Fl(v) : done(mkP(b, e));
  }
  if (b.k === 'P' && isInt(e)) return simpPow(b.b, simpMul([b.e, e]));
  if (b.k === 'P' && isNum(b.e) && isInt(b.e) && isNum(e) && b.e.p % 2 !== 0) return simpPow(b.b, simpMul([b.e, e]));
  if (b.k === 'M' && isInt(e)) return simpMul(b.t.map(f => simpPow(f, e)));
  if (b.k === 'Fn' && b.n === 'abs' && isInt(e) && e.p % 2 === 0) return simpPow(b.a[0], e);
  if (isS(b, 'e')) {
    if (e.k === 'Fn' && e.n === 'ln' && !e.user) return e.a[0];
    if (e.k === 'M') { const lnI = e.t.findIndex(f => f.k === 'Fn' && f.n === 'ln' && !f.user); if (lnI >= 0 && e.t.every((f, i) => i === lnI || isNum(f))) return simpPow(e.t[lnI].a[0], simpMul(e.t.filter((_, i) => i !== lnI))); }
  }
  return done(mkP(b, e));
}
/* exact trig */
const SQ2_2 = () => done(mkM([HALF, done(mkP(N(2), HALF))]));
const SQ3_2 = () => done(mkM([HALF, done(mkP(N(3), HALF))]));
function sin12(k) { // sin(k·π/12)
  let a = ((k % 24) + 24) % 24, sg = 1;
  if (a >= 12) { sg = -1; a -= 12; }
  if (a > 6) a = 12 - a;
  const v = { 0: ZERO, 2: HALF, 3: SQ2_2(), 4: SQ3_2(), 6: ONE }[a];
  if (!v) return null;
  return sg < 0 ? simpMul([NEG1, v]) : v;
}
function piCoef(u) { // u = c·π with rational c → c
  if (isZero(u)) return ZERO;
  if (isS(u, 'pi')) return ONE;
  if (u.k === 'M' && u.t.length === 2 && u.t[0].k === 'N' && isS(u.t[1], 'pi')) return u.t[0];
  return null;
}
const isNegE = u => (isNum(u) && val(u) < 0) || (u.k === 'M' && isNum(u.t[0]) && val(u.t[0]) < 0);
const negE = u => simpMul([NEG1, u]);
function approxConst(e) { try { const v = GE.compile(toAst(e))(GE.S, []); return typeof v === 'number' ? v : NaN; } catch (err) { return NaN; } }
function simpFn(orig, a) {
  const n = orig.n;
  if (orig.user) return done(mkFn(n, a, { user: true, primes: orig.primes, ast: orig.ast }));
  const u = a[0];
  const rad = !GE || GE.ANG === 1;
  switch (n) {
    case 'exp': return simpPow(S('e'), u);
    case 'sqrt': return simpPow(u, HALF);
    case 'cbrt': return simpPow(u, N(1, 3));
    case 'nthroot': if (a[1] && isNum(a[1])) return simpPow(u, nInv(a[1])); break;
    case 'ln':
      if (isOne(u)) return ZERO;
      if (isS(u, 'e')) return ONE;
      if (u.k === 'P' && isS(u.b, 'e')) return u.e;
      if (u.k === 'F') return Fl(Math.log(u.v));
      break;
    case 'log':
      if (isOne(u)) return ZERO;
      if (u.k === 'N' && u.q === 1 && u.p > 0) { const l = Math.round(Math.log10(u.p)); if (Math.pow(10, l) === u.p) return N(l); }
      if (u.k === 'F') return Fl(Math.log10(u.v));
      break;
    case 'logbase': if (a[1] && key(a[0]) === key(a[1])) return ONE; if (isOne(u)) return ZERO; break;
    case 'abs':
      if (isNum(u)) return u.k === 'N' ? N(Math.abs(u.p), u.q) : Fl(Math.abs(u.v));
      if (u.k === 'P' && isNum(u.e) && isInt(u.e) && u.e.p % 2 === 0) return u;
      if (isNegE(u)) return simpFn(orig, [negE(u)]);
      break;
    case 'sin': case 'cos': case 'tan': case 'sec': case 'csc': case 'cot': {
      if (rad) {
        const c = piCoef(u);
        if (c && c.k === 'N' && Number.isInteger(c.p * 12 / c.q)) {
          const k = c.p * 12 / c.q, s = sin12(k), co = sin12(k + 6);
          const pick = { sin: s, cos: co, tan: s && co && !isZero(co) ? simpMul([s, simpPow(co, NEG1)]) : null, csc: s && !isZero(s) ? simpPow(s, NEG1) : null, sec: co && !isZero(co) ? simpPow(co, NEG1) : null, cot: s && co && !isZero(s) ? simpMul([co, simpPow(s, NEG1)]) : null }[n];
          if (pick) return simp(pick);
        }
      }
      if (u.k === 'F') return Fl(GE.FN[n].f(u.v));
      if (isNegE(u)) { const inner = simpFn(orig, [negE(u)]); return (n === 'cos' || n === 'sec') ? inner : simpMul([NEG1, inner]); }
      break;
    }
    case 'sinh': case 'tanh': case 'arcsin': case 'arctan': case 'arcsinh': case 'arctanh':
      if (isZero(u)) return ZERO;
      if (u.k === 'F') return Fl(GE.FN[n].f(u.v));
      if (rad && (n === 'arcsin' || n === 'arctan')) { const r = invTrig(n, u); if (r) return r; }
      if (isNegE(u)) return simpMul([NEG1, simpFn(orig, [negE(u)])]);
      break;
    case 'cosh': if (isZero(u)) return ONE; if (isNegE(u)) return simpFn(orig, [negE(u)]); if (u.k === 'F') return Fl(Math.cosh(u.v)); break;
    case 'arccos': if (rad) { const r = invTrig('arcsin', u); if (r) return simpAdd([simpMul([HALF, S('pi')]), simpMul([NEG1, r])]); } if (u.k === 'F') return Fl(Math.acos(u.v)); break;
    default:
      if (a.every(x => x.k === 'F' || x.k === 'N') && a.some(x => x.k === 'F') && GE && GE.FN[n] && GE.FN[n].kind === 's') { const v = GE.FN[n].f(...a.map(val)); if (typeof v === 'number') return Fl(v); }
  }
  return done(mkFn(n, a));
}
function invTrig(n, u) {
  if (dep(u, 'x') || u.k === 'R') return null;
  const x = approxConst(u); if (!Number.isFinite(x)) return null;
  const table = n === 'arcsin' ? [[0, 0], [0.5, 6], [Math.SQRT1_2, 4], [Math.sqrt(3) / 2, 3], [1, 2]] : [[0, 0], [1 / Math.sqrt(3), 6], [1, 4], [Math.sqrt(3), 3]];
  for (const [v, d] of table) for (const sg of [1, -1]) if (Math.abs(x - sg * v) < 1e-13) return d === 0 ? ZERO : simpMul([N(sg, d), S('pi')]);
  return null;
}

/* ======================= builders ======================= */
const add = (...xs) => simpAdd(xs.map(simp));
const mul = (...xs) => simpMul(xs.map(simp));
const pow = (b, e) => simpPow(simp(b), simp(e));
const div = (a, b) => mul(a, pow(b, NEG1));
const neg = x => mul(NEG1, x);
const fn = (n, ...a) => simpFn({ n }, a.map(simp));
const lnabs = u => fn('ln', fn('abs', u));
const mulList = l => l.length === 0 ? ONE : l.length === 1 ? simp(l[0]) : simpMul(l.map(simp));
function dI(e, v) { try { return simp(fromAst(GE.D(toAst(e), v))); } catch (err) { return null; } }

/* ======================= expand ======================= */
function termsOf(e) { return e.k === 'A' ? e.t : [e]; }
function expandI(e, depth = 0) {
  e = simp(e);
  if (depth > 30) return e;
  switch (e.k) {
    case 'A': return simpAdd(e.t.map(t => expandI(t, depth + 1)));
    case 'M': {
      let acc = [ONE];
      for (const f of e.t) {
        const ft = termsOf(expandI(f, depth + 1));
        if (acc.length * ft.length > 4000) return e;
        const next = [];
        for (const x of acc) for (const y of ft) next.push(simpMul([x, y]));
        acc = next;
      }
      return simpAdd(acc);
    }
    case 'P':
      if (e.b.k === 'A' && isInt(e.e) && e.e.p > 1 && e.e.p <= 16) {
        const b = expandI(e.b, depth + 1); let acc = [ONE];
        for (let i = 0; i < e.e.p; i++) { const next = []; for (const x of acc) for (const y of termsOf(b)) next.push(simpMul([x, y])); acc = termsOf(simpAdd(next)); if (acc.length > 4000) return e; }
        return simpAdd(acc);
      }
      return e;
  }
  return e;
}

/* ======================= polynomials (rational coefficients) ======================= */
function polyCoeffs(e, v) {
  const ex = expandI(e); const co = [];
  for (const t of termsOf(ex)) {
    const [c, rest] = splitCoef(t);
    if (c.k !== 'N') return null;
    let d = 0;
    if (rest) {
      if (isS(rest, v)) d = 1;
      else if (rest.k === 'P' && isS(rest.b, v) && isInt(rest.e) && rest.e.p > 0) d = rest.e.p;
      else return null;
    }
    co[d] = co[d] ? nAdd(co[d], c) : c;
  }
  for (let i = 0; i < co.length; i++) if (!co[i]) co[i] = ZERO;
  while (co.length > 1 && isZero(co[co.length - 1])) co.pop();
  return co.length ? co : [ZERO];
}
const pdeg = p => p.length - 1;
function polyToI(p, v) { const ts = []; p.forEach((c, i) => { if (!isZero(c)) ts.push(mul(c, i === 0 ? ONE : pow(S(v), N(i)))); }); return ts.length ? simpAdd(ts) : ZERO; }
function pdiv(a, b) {
  const q = new Array(Math.max(1, a.length - b.length + 1)).fill(ZERO); let r = a.slice();
  const lb = b[b.length - 1];
  while (r.length >= b.length && !(r.length === 1 && isZero(r[0]))) {
    const d = r.length - b.length, c = nMul(r[r.length - 1], nInv(lb));
    q[d] = c;
    for (let i = 0; i < b.length; i++) r[i + d] = nAdd(r[i + d], nNeg(nMul(c, b[i])));
    r.pop(); while (r.length > 1 && isZero(r[r.length - 1])) r.pop();
    if (r.length < b.length) break;
  }
  return [q, r];
}
function peval(p, x) { let r = ZERO; for (let i = p.length - 1; i >= 0; i--) r = nAdd(nMul(r, x), p[i]); return r; }
function pderiv(p) { return p.length <= 1 ? [ZERO] : p.slice(1).map((c, i) => nMul(c, N(i + 1))); }
function pmul(a, b) { const r = new Array(a.length + b.length - 1).fill(ZERO); a.forEach((x, i) => b.forEach((y, j) => r[i + j] = nAdd(r[i + j], nMul(x, y)))); return r; }
function divisors(n) { n = Math.abs(n); if (n === 0 || n > 1e8) return n === 0 ? [] : null; const d = []; for (let i = 1; i * i <= n; i++) if (n % i === 0) { d.push(i); if (i * i !== n) d.push(n / i); } return d; }
function rationalRoots(p) { // returns roots with multiplicity
  if (p.some(c => c.k !== 'N')) return null;
  let L = 1; for (const c of p) L = L / igcd(L, c.q) * c.q;
  let ints = p.map(c => c.p * (L / c.q)); const roots = [];
  while (ints.length > 1 && ints[0] === 0) { roots.push(ZERO); ints = ints.slice(1); }
  let cur = ints.map(x => N(x));
  for (;;) {
    if (cur.length <= 1) break;
    const a0 = cur[0].p * 1, an = cur[cur.length - 1].p;
    if (!Number.isInteger(a0) || !Number.isInteger(an)) break;
    const ps = divisors(a0), qs = divisors(an); if (!ps || !qs) break;
    let found = null;
    outer: for (const pp of ps) for (const qq of qs) for (const sg of [1, -1]) { const r = N(sg * pp, qq); if (isZero(peval(cur, r))) { found = r; break outer; } }
    if (!found) break;
    roots.push(found);
    cur = pdiv(cur, [nNeg(found), ONE])[0];
    let Lc = 1; for (const c of cur) Lc = Lc / igcd(Lc, c.q) * c.q; cur = cur.map(c => N(c.p * (Lc / c.q)));
  }
  return { roots, rest: cur };
}

/* ======================= integration ======================= */
function linear(e, v) {
  const ex = expandI(e); const as = [], bs = [];
  for (const t of termsOf(ex)) {
    if (!dep(t, v)) { bs.push(t); continue; }
    if (isS(t, v)) { as.push(ONE); continue; }
    if (t.k === 'M') { const i = t.t.findIndex(f => isS(f, v)); if (i >= 0 && t.t.every((f, j) => j === i || !dep(f, v))) { as.push(mulList(t.t.filter((_, j) => j !== i))); continue; } }
    return null;
  }
  if (!as.length) return null;
  const a = simpAdd(as); if (isZero(a)) return null;
  return { a, b: bs.length ? simpAdd(bs) : ZERO };
}
const TRIG_ANTI = {
  sin: u => neg(fn('cos', u)), cos: u => fn('sin', u), tan: u => neg(lnabs(fn('cos', u))),
  sec: u => lnabs(add(fn('sec', u), fn('tan', u))), csc: u => neg(lnabs(add(fn('csc', u), fn('cot', u)))), cot: u => lnabs(fn('sin', u)),
  sinh: u => fn('cosh', u), cosh: u => fn('sinh', u), tanh: u => fn('ln', fn('cosh', u)),
  ln: u => add(mul(u, fn('ln', u)), neg(u)), log: u => div(add(mul(u, fn('ln', u)), neg(u)), fn('ln', N(10))),
  exp: u => pow(S('e'), u), arctan: u => add(mul(u, fn('arctan', u)), mul(N(-1, 2), fn('ln', add(ONE, pow(u, N(2)))))),
  arcsin: u => add(mul(u, fn('arcsin', u)), pow(add(ONE, neg(pow(u, N(2)))), HALF)),
  arccos: u => add(mul(u, fn('arccos', u)), neg(pow(add(ONE, neg(pow(u, N(2)))), HALF))),
  abs: u => mul(HALF, u, fn('abs', u)),
};
function integ(e, v, d = 0) {
  if (d > 12) return null;
  e = simp(e);
  if (!dep(e, v)) return mul(e, S(v));
  if (e.k === 'A') { const parts = []; for (const t of e.t) { const r = integ(t, v, d + 1); if (!r) return null; parts.push(r); } return simpAdd(parts); }
  let fs;
  if (e.k === 'M') {
    const cs = [], vs = [];
    for (const f of e.t) (dep(f, v) ? vs : cs).push(f);
    if (cs.length) { const r = integ(mulList(vs), v, d + 1); return r ? mul(...cs, r) : null; }
    fs = vs;
  } else fs = [e];
  let r = fs.length === 1 ? int1(fs[0], v, d) : intProd(fs, v, d);
  if (r) return r;
  r = intSubst(e, fs, v, d); if (r) return r;
  r = intRational(e, v); if (r) return r;
  const ex = expandI(e); if (key(ex) !== key(e)) { r = integ(ex, v, d + 1); if (r) return r; }
  return null;
}
function int1(f, v, d) {
  if (isS(f, v)) return mul(HALF, pow(S(v), N(2)));
  if (f.k === 'P') {
    const b = f.b, ex = f.e;
    if (!dep(ex, v)) {
      if (isS(b, v)) return isNum(ex) && val(ex) === -1 ? lnabs(S(v)) : div(pow(S(v), add(ex, ONE)), add(ex, ONE));
      const L = linear(b, v);
      if (L) return isNum(ex) && val(ex) === -1 ? div(lnabs(b), L.a) : div(pow(b, add(ex, ONE)), mul(L.a, add(ex, ONE)));
      if (b.k === 'Fn' && !b.user && isInt(ex) && ex.p === 2) {
        const Lu = linear(b.a[0], v), u = b.a[0];
        if (Lu) {
          if (b.n === 'sec') return div(fn('tan', u), Lu.a);
          if (b.n === 'csc') return div(neg(fn('cot', u)), Lu.a);
          if (b.n === 'sin') return integ(add(HALF, mul(N(-1, 2), fn('cos', mul(N(2), u)))), v, d + 1);
          if (b.n === 'cos') return integ(add(HALF, mul(HALF, fn('cos', mul(N(2), u)))), v, d + 1);
          if (b.n === 'tan') return integ(add(pow(fn('sec', u), N(2)), NEG1), v, d + 1);
          if (b.n === 'cot') return integ(add(pow(fn('csc', u), N(2)), NEG1), v, d + 1);
        }
      }
      if (isNum(ex) && val(ex) === -0.5) {
        const p = polyCoeffs(b, v);
        if (p && p.length === 3 && isZero(p[1])) {
          const al = p[2], ga = p[0];
          if (val(al) < 0 && val(ga) > 0) { const sa = pow(nNeg(al), HALF); return div(fn('arcsin', div(mul(sa, S(v)), pow(ga, HALF))), sa); }
          if (val(al) > 0) { const sa = pow(al, HALF); return div(lnabs(add(mul(sa, S(v)), pow(b, HALF))), sa); }
        }
      }
    }
    if (!dep(b, v)) {
      const L = linear(ex, v);
      if (L) return isS(b, 'e') ? div(f, L.a) : div(f, mul(L.a, fn('ln', b)));
    }
    return null;
  }
  if (f.k === 'Fn' && !f.user && f.a.length === 1 && TRIG_ANTI[f.n]) {
    const L = linear(f.a[0], v); if (L) return div(TRIG_ANTI[f.n](f.a[0]), L.a);
  }
  return null;
}
const isPolyFactor = (f, v) => isS(f, v) || (f.k === 'P' && isS(f.b, v) && isInt(f.e) && f.e.p > 0) || (f.k === 'A' && (() => { const p = polyCoeffs(f, v); return p && p.length > 1; })());
function simpleTranscendental(g, v) {
  if (g.k === 'P' && !dep(g.b, v) && linear(g.e, v)) return true;
  if (g.k === 'Fn' && !g.user && ['sin', 'cos', 'sinh', 'cosh', 'exp'].includes(g.n) && linear(g.a[0], v)) return true;
  return false;
}
function intProd(fs, v, d) {
  // sec·tan, csc·cot
  if (fs.length === 2) {
    const [a, b] = fs;
    for (const [x, y] of [[a, b], [b, a]]) {
      if (x.k === 'Fn' && y.k === 'Fn' && !x.user && !y.user && key(x.a[0]) === key(y.a[0])) {
        const L = linear(x.a[0], v);
        if (L && x.n === 'sec' && y.n === 'tan') return div(x, L.a);
        if (L && x.n === 'csc' && y.n === 'cot') return div(neg(x), L.a);
      }
      // e^{L1} · sin/cos(L2)
      if (x.k === 'P' && isS(x.b, 'e') && y.k === 'Fn' && (y.n === 'sin' || y.n === 'cos') && !y.user) {
        const L1 = linear(x.e, v), L2 = linear(y.a[0], v);
        if (L1 && L2) {
          const A = L1.a, B = L2.a, den = add(pow(A, N(2)), pow(B, N(2))), u = y.a[0];
          const inner = y.n === 'sin' ? add(mul(A, fn('sin', u)), neg(mul(B, fn('cos', u)))) : add(mul(A, fn('cos', u)), mul(B, fn('sin', u)));
          return div(mul(x, inner), den);
        }
      }
    }
  }
  // integration by parts with a polynomial part
  const poly = fs.filter(f => isPolyFactor(f, v)), rest = fs.filter(f => !isPolyFactor(f, v));
  if (poly.length && rest.length === 1) {
    const P = mulList(poly), g = rest[0];
    if (simpleTranscendental(g, v)) {
      const G = integ(g, v, d + 1); if (!G) return null;
      const dP = dI(P, v); if (!dP) return null;
      const second = isZero(dP) ? ZERO : integ(mul(dP, G), v, d + 1); if (!second) return null;
      return add(mul(P, G), neg(second));
    }
    if (g.k === 'Fn' && !g.user && ['ln', 'arctan', 'arcsin', 'arccos', 'log'].includes(g.n) && linear(g.a[0], v)) {
      const IP = integ(P, v, d + 1); if (!IP) return null;
      const dg = dI(g, v); if (!dg) return null;
      const second = integ(mul(dg, IP), v, d + 1); if (!second) return null;
      return add(mul(g, IP), neg(second));
    }
  }
  return null;
}
function replaceKey(e, k, repl) {
  if (key(e) === k) return repl;
  switch (e.k) {
    case 'A': return mkA(e.t.map(x => replaceKey(x, k, repl)));
    case 'M': return mkM(e.t.map(x => replaceKey(x, k, repl)));
    case 'P': return mkP(replaceKey(e.b, k, repl), replaceKey(e.e, k, repl));
    case 'Fn': return mkFn(e.n, e.a.map(x => replaceKey(x, k, repl)), { user: e.user, primes: e.primes });
  }
  return e;
}
let uCount = 0;
function intSubst(e, fs, v, d) {
  const cands = new Map();
  const addC = g => { if (!g || !dep(g, v) || isS(g, v) || linear(g, v)) return; cands.set(key(g), g); };
  const scan = f => {
    if (f.k === 'Fn' && !f.user) { addC(f); f.a.forEach(addC); }
    if (f.k === 'P') { addC(f.b); if (dep(f.e, v)) addC(f.e); if (f.b.k === 'Fn') f.b.a.forEach(addC); }
  };
  fs.forEach(scan);
  for (const [k, g] of cands) {
    const dg = dI(g, v); if (!dg || isZero(dg)) continue;
    const ratio = simp(div(e, dg));
    const U = '_u' + (uCount++);
    const sub = simp(replaceKey(ratio, k, S(U)));
    if (dep(sub, v)) continue;
    const G = integ(sub, U, d + 1);
    if (G) return simp(replaceKey(G, key(S(U)), g));
  }
  return null;
}
function intRational(e, v) {
  const fs = e.k === 'M' ? e.t : [e]; const num = [], den = [];
  for (const f of fs) { if (f.k === 'P' && isInt(f.e) && f.e.p < 0) den.push(simpPow(f.b, N(-f.e.p))); else num.push(f); }
  if (!den.length) return null;
  const nP = polyCoeffs(mulList(num), v), dP = polyCoeffs(mulList(den), v);
  if (!nP || !dP || pdeg(dP) < 1) return null;
  const [q, r] = pdiv(nP, dP);
  const parts = [];
  if (q.some(c => !isZero(c))) { const Q = integ(polyToI(q, v), v); if (!Q) return null; parts.push(Q); }
  if (r.every(c => isZero(c))) return parts.length ? simpAdd(parts) : ZERO;
  const rr = rationalRoots(dP); if (!rr) return null;
  const roots = rr.roots, keys = roots.map(key);
  if (new Set(keys).size !== keys.length) return null; // repeated roots unsupported
  const dD = pderiv(dP); let rem = r.slice();
  for (const root of roots) {
    const A = nMul(peval(r, root), nInv(peval(dD, root)));
    parts.push(mul(A, lnabs(add(S(v), nNeg(root)))));
    const cof = pdiv(dP, [nNeg(root), ONE])[0];
    const sub = pmul([A], cof);
    for (let i = 0; i < sub.length; i++) rem[i] = nAdd(rem[i] || ZERO, nNeg(sub[i]));
  }
  while (rem.length > 1 && isZero(rem[rem.length - 1])) rem.pop();
  if (rem.every(c => isZero(c))) return simpAdd(parts);
  let lin = [ONE]; for (const root of roots) lin = pmul(lin, [nNeg(root), ONE]);
  const quad = pdiv(dP, lin)[0], [r2, rz] = pdiv(rem, lin);
  if (rz.some(c => !isZero(c)) || pdeg(quad) !== 2 || pdeg(r2) > 1) return null;
  const [g, b, a] = quad, A = r2[1] || ZERO, B = r2[0] || ZERO;
  const disc = nAdd(nMul(b, b), nNeg(nMul(N(4), nMul(a, g))));
  if (val(disc) >= 0) return null;
  const quadI = polyToI(quad, v), sq = pow(nNeg(disc), HALF);
  parts.push(mul(div(A, mul(N(2), a)), fn('ln', quadI)));
  const coef = nAdd(B, nNeg(nMul(A, nMul(b, nInv(nMul(N(2), a))))));
  parts.push(mul(coef, N(2), pow(sq, NEG1), fn('arctan', div(add(mul(N(2), a, S(v)), b), sq))));
  return simpAdd(parts);
}

/* ======================= rational cancellation ======================= */
function symVars(e, out = new Set()) {
  if (e.k === 'S') { if (e.n !== 'pi' && e.n !== 'e') out.add(e.n); }
  else if (e.k === 'A' || e.k === 'M') e.t.forEach(x => symVars(x, out));
  else if (e.k === 'P') { symVars(e.b, out); symVars(e.e, out); }
  else if (e.k === 'Fn') { out.add('#fn'); e.a.forEach(x => symVars(x, out)); }
  else if (e.k === 'R') out.add('#raw');
  return out;
}
function pmonic(p) { const l = p[p.length - 1]; return p.map(c => nMul(c, nInv(l))); }
function pgcd(a, b) {
  a = a.slice(); b = b.slice();
  for (let i = 0; i < 64; i++) {
    if (b.length === 1 && isZero(b[0])) return pmonic(a);
    const r = pdiv(a, b)[1];
    if (r.some(c => c.k !== 'N')) return [ONE];
    a = b; b = r.length ? r : [ZERO];
  }
  return [ONE];
}
function ratOf(e, v) { // e -> [numPoly, denPoly] or null
  const fs = e.k === 'M' ? e.t : [e]; const num = [], den = [];
  for (const f of fs) { if (f.k === 'P' && isInt(f.e) && f.e.p < 0) den.push(simpPow(f.b, N(-f.e.p))); else num.push(f); }
  const nP = polyCoeffs(mulList(num), v); if (!nP) return null;
  const dP = den.length ? polyCoeffs(mulList(den), v) : [ONE]; if (!dP) return null;
  return [nP, dP];
}
function fromRat(nP, dP, v) {
  const g = pgcd(nP, dP);
  if (pdeg(g) >= 1) { nP = pdiv(nP, g)[0]; dP = pdiv(dP, g)[0]; }
  const lead = dP[dP.length - 1]; // keep denominator monic
  nP = nP.map(c => nMul(c, nInv(lead))); dP = dP.map(c => nMul(c, nInv(lead)));
  const n = polyToI(nP, v), d = polyToI(dP, v);
  return pdeg(dP) === 0 ? n : simpMul([n, simpPow(d, NEG1)]);
}
function cancelNode(e) {
  const vs = symVars(e); if (vs.size !== 1) return e; const v = [...vs][0]; if (v.startsWith('#')) return e;
  if (e.k === 'M' && e.t.some(f => f.k === 'P' && isInt(f.e) && f.e.p < 0 && dep(f.b, v))) {
    const r = ratOf(e, v); if (!r || pdeg(r[1]) < 1 || pdeg(r[0]) > 40 || pdeg(r[1]) > 40) return e;
    if (pdeg(pgcd(r[0], r[1])) < 1) return e;
    return fromRat(r[0], r[1], v);
  }
  if (e.k === 'A' && e.t.length <= 12 && e.t.some(t => t.k === 'M' && t.t.some(f => f.k === 'P' && isInt(f.e) && f.e.p < 0 && dep(f.b, v)))) {
    let N0 = [ZERO], D0 = [ONE];
    for (const t of e.t) {
      const r = ratOf(t, v); if (!r) return e;
      const g = pgcd(D0, r[1]); const dq = pdiv(r[1], g)[0];
      N0 = padd(pmul(N0, dq), pmul(r[0], pdiv(D0, g)[0])); D0 = pmul(D0, dq);
      if (pdeg(D0) > 30) return e;
    }
    const cand = fromRat(N0, D0, v);
    return latexI(cand).length < latexI(e).length ? cand : e;
  }
  return e;
}
function padd(a, b) { const r = []; for (let i = 0; i < Math.max(a.length, b.length); i++) r[i] = nAdd(a[i] || ZERO, b[i] || ZERO); while (r.length > 1 && isZero(r[r.length - 1])) r.pop(); return r; }
function cancelPass(e) {
  switch (e.k) {
    case 'A': e = simpAdd(e.t.map(cancelPass)); break;
    case 'M': e = simpMul(e.t.map(cancelPass)); break;
    case 'P': e = simpPow(cancelPass(e.b), cancelPass(e.e)); break;
    case 'Fn': e = simpFn(e, e.a.map(cancelPass)); break;
    default: return e;
  }
  return (e.k === 'A' || e.k === 'M') ? cancelNode(e) : e;
}

/* ======================= factor ======================= */
function factorI(e) {
  e = simp(e);
  const vars = new Set(); (function sc(x) { if (x.k === 'S' && x.n !== 'pi' && x.n !== 'e') vars.add(x.n); ['t', 'a'].forEach(k => x[k] && x[k].forEach(sc)); if (x.k === 'P') { sc(x.b); sc(x.e); } })(e);
  if (vars.size === 1) {
    const v = [...vars][0], p = polyCoeffs(e, v);
    if (p && pdeg(p) >= 2) {
      const rr = rationalRoots(p);
      if (rr && rr.roots.length) {
        const fs = []; let lead = p[p.length - 1];
        const counts = new Map(); for (const r of rr.roots) counts.set(key(r), { r, n: (counts.get(key(r)) || { n: 0 }).n + 1 });
        for (const { r, n } of counts.values()) {
          const lf = r.q === 1 ? add(S(v), N(-r.p)) : add(mul(N(r.q), S(v)), N(-r.p));
          lead = nMul(lead, N(1, r.q ** n));
          fs.push(n > 1 ? done(mkP(lf, N(n))) : lf);
        }
        const restDeg = pdeg(rr.rest);
        if (restDeg >= 1) { let lr = rr.rest[rr.rest.length - 1]; fs.push(simp(polyToI(rr.rest.map(c => nMul(c, nInv(lr))), v))); }
        return done(mkM(isOne(lead) ? fs.sort(cmpFactor) : [lead, ...fs.sort(cmpFactor)]));
      }
    }
  }
  if (e.k === 'A') { // common factor
    const ts = e.t.map(splitCoef);
    if (ts.every(([c]) => c.k === 'N')) {
      let g = Math.abs(ts[0][0].p), l = ts[0][0].q;
      for (const [c] of ts) { g = igcd(g, c.p); l = l / igcd(l, c.q) * c.q; }
      const common = []; const first = ts[0][1] ? (ts[0][1].k === 'M' ? ts[0][1].t : [ts[0][1]]) : [];
      for (const f of first) {
        const b = f.k === 'P' ? f.b : f, ex = f.k === 'P' ? f.e : ONE; if (!isNum(ex) || val(ex) <= 0) continue;
        let m = val(ex), ok = true;
        for (const [, r] of ts.slice(1)) { const fs2 = r ? (r.k === 'M' ? r.t : [r]) : []; const h = fs2.find(x => key(x.k === 'P' ? x.b : x) === key(b)); if (!h) { ok = false; break; } const he = h.k === 'P' ? h.e : ONE; if (!isNum(he)) { ok = false; break; } m = Math.min(m, val(he)); }
        if (ok && m > 0) common.push(simpPow(b, N(m)));
      }
      const cf = mul(N(g, l), ...common);
      if (!isOne(cf)) return done(mkM([...(cf.k === 'M' ? cf.t : [cf]), simp(div(e, cf))]));
    }
  }
  return e;
}

/* ======================= LaTeX ======================= */
const MQ_BUILTIN = new Set('arg deg det dim exp gcd hom inf ker lg lim ln log max min sup sin cos tan arcsin arccos arctan sinh cosh tanh sec csc cot coth'.split(' '));
const GREEK = new Set(['alpha', 'beta', 'gamma', 'delta', 'epsilon', 'varepsilon', 'zeta', 'eta', 'theta', 'vartheta', 'iota', 'kappa', 'lambda', 'mu', 'nu', 'xi', 'pi', 'rho', 'sigma', 'tau', 'upsilon', 'phi', 'varphi', 'chi', 'psi', 'omega', 'Gamma', 'Delta', 'Theta', 'Lambda', 'Xi', 'Pi', 'Sigma', 'Upsilon', 'Phi', 'Psi', 'Omega']);
function symLatex(n) {
  const [b, sub] = n.split('_');
  const base = GREEK.has(b) ? '\\' + b : b.length > 1 ? `\\operatorname{${b}}` : b;
  return sub !== undefined ? `${base}_{${sub}}` : base;
}
function fmtFloat(v) {
  if (!Number.isFinite(v)) return Number.isNaN(v) ? '\\operatorname{undefined}' : (v > 0 ? '\\infty' : '-\\infty');
  let s = Number(v.toPrecision(12)).toString();
  if (/e/.test(s)) { const [m, ex] = v.toExponential(8).split('e'); s = `${Number(m)}\\cdot10^{${Number(ex)}}`; }
  return s;
}
function isNegTerm(t) { return (isNum(t) && val(t) < 0) || (t.k === 'M' && isNum(t.t[0]) && val(t.t[0]) < 0); }
function negTerm(t) {
  if (isNum(t)) return t.k === 'N' ? N(-t.p, t.q) : Fl(-t.v);
  const c = nNeg(t.t[0]); const rest = t.t.slice(1);
  if (isOne(c)) return rest.length === 1 ? rest[0] : mkM(rest);
  return mkM([c, ...rest]);
}
function latexI(e) {
  switch (e.k) {
    case 'N': return e.q === 1 ? String(e.p) : `${e.p < 0 ? '-' : ''}\\frac{${Math.abs(e.p)}}{${e.q}}`;
    case 'F': return fmtFloat(e.v);
    case 'S': return symLatex(e.n);
    case 'A': {
      let s = '';
      e.t.forEach((t, i) => { if (i === 0) s += latexI(t); else if (isNegTerm(t)) s += '-' + latexI(negTerm(t)); else s += '+' + latexI(t); });
      return s;
    }
    case 'M': return mulLatex(e.t);
    case 'P': {
      if (isNum(e.e) && val(e.e) < 0) return mulLatex([e]);
      return powLatex(e.b, e.e);
    }
    case 'Fn': return fnLatex(e);
    case 'R': return astLatex(e.ast);
  }
  return '';
}
function dispRank(f) {
  if (isNum(f)) return 0;
  const b = f.k === 'P' ? f.b : f;
  if (b.k === 'S') return b.n === 'pi' ? 1 : b.n === 'e' ? 3 : 2;
  if (f.k === 'P' && isNum(f.e) && e2(f.e)) return 4;
  if (b.k === 'Fn') return 5;
  if (b.k === 'A') return 6;
  return 7;
}
function e2(x) { return x.k === 'N' && x.q !== 1; }
function factorLatex(f) {
  if (f.k === 'A' || (f.k === 'N' && f.q !== 1 && false)) return `\\left(${latexI(f)}\\right)`;
  if (f.k === 'F' && f.v < 0) return `\\left(${latexI(f)}\\right)`;
  return latexI(f);
}
function joinFactors(fs) {
  const sorted = fs.slice().sort((a, b) => dispRank(a) - dispRank(b));
  let s = '';
  for (const f of sorted) {
    const l = factorLatex(f);
    if (s && /^[0-9.]/.test(l)) s += '\\cdot ';
    else if (s && /\\[a-zA-Z]+$/.test(s) && /^[a-zA-Z]/.test(l)) s += ' ';
    s += l;
  }
  return s;
}
function mulLatex(t) {
  let c = ONE; const num = [], den = [];
  for (const f of t) {
    if (isNum(f)) { c = nMul(c, f); continue; }
    if (f.k === 'P' && isNum(f.e) && val(f.e) < 0) { const ne = nNeg(f.e); den.push(isOne(ne) ? f.b : mkP(f.b, ne)); }
    else num.push(f);
  }
  const neg = val(c) < 0; if (neg) c = nNeg(c);
  const sign = neg ? '-' : '';
  if (c.k === 'F') {
    const top = [c, ...num];
    return sign + (den.length ? `\\frac{${joinFactors(top)}}{${joinFactors(den)}}` : joinFactors(top));
  }
  const tn = c.p !== 1 ? [N(c.p)] : [], bn = c.q !== 1 ? [N(c.q)] : [];
  if (den.length || bn.length) {
    const top = num.length || tn.length ? joinFactors([...tn, ...num]) : '1';
    const bot = joinFactors([...bn, ...den]);
    // single sum in numerator doesn't need parentheses inside \frac
    const topS = num.length === 1 && !tn.length && num[0].k === 'A' ? latexI(num[0]) : top;
    const botS = den.length === 1 && !bn.length && den[0].k === 'A' ? latexI(den[0]) : bot;
    return `${sign}\\frac{${topS}}{${botS}}`;
  }
  if (!num.length) return sign + String(c.p);
  return sign + joinFactors([...tn, ...num]);
}
function powLatex(b, e) {
  if (e.k === 'N' && e.p === 1 && e.q === 2) return `\\sqrt{${latexI(b)}}`;
  if (e.k === 'N' && e.p === 1 && e.q > 2) return `\\sqrt[${e.q}]{${latexI(b)}}`;
  const el = latexI(e);
  if (b.k === 'Fn' && !b.user && b.n !== 'abs' && b.n !== 'fact' && isInt(e) && e.p > 0 && b.a.length === 1) {
    const nm = MQ_BUILTIN.has(b.n) ? `\\${b.n}` : `\\operatorname{${b.n}}`;
    return `${nm}^{${el}}\\left(${latexI(b.a[0])}\\right)`;
  }
  let bl = latexI(b);
  const needParen = b.k === 'A' || b.k === 'M' || b.k === 'P' || (b.k === 'N' && (b.p < 0 || b.q !== 1)) || (b.k === 'F' && b.v < 0) || (b.k === 'Fn' && !['abs'].includes(b.n)) || b.k === 'R';
  if (needParen) bl = `\\left(${bl}\\right)`;
  return `${bl}^{${el}}`;
}
function fnLatex(e) {
  const args = e.a.map(latexI);
  if (e.user) return `${symLatex(e.n)}${"'".repeat(e.primes || 0)}\\left(${args.join(',')}\\right)`;
  switch (e.n) {
    case 'abs': return `\\left|${args[0]}\\right|`;
    case 'fact': { const x = e.a[0]; const l = (x.k === 'S' || (x.k === 'N' && x.q === 1 && x.p >= 0)) ? args[0] : `\\left(${args[0]}\\right)`; return l + '!'; }
    case 'logbase': return `\\log_{${args[1]}}\\left(${args[0]}\\right)`;
    case 'nthroot': return `\\sqrt[${args[1]}]{${args[0]}}`;
    case 'sqrt': return `\\sqrt{${args[0]}}`;
  }
  const nm = MQ_BUILTIN.has(e.n) ? `\\${e.n}` : `\\operatorname{${e.n}}`;
  return `${nm}\\left(${args.join(',')}\\right)`;
}
const OPL = { '=': '=', '<': '<', '>': '>', '<=': '\\le ', '>=': '\\ge ', '~': '\\sim ' };
function astLatex(a) {
  if (!a || typeof a !== 'object') return '';
  const L = x => x ? latexI(fromAst(x)) : '';
  switch (a.t) {
    case 'num': return a.v === Infinity ? '\\infty' : a.v === -Infinity ? '-\\infty' : fmtFloat(a.v);
    case 'pw': return `\\left\\{${[...a.cases.map(c => astLatex(c.c) + (c.v ? ':' + L(c.v) : '')), ...(a.def ? [L(a.def)] : [])].join(',')}\\right\\}`;
    case 'list': return `\\left[${a.items.map(L).join(',')}\\right]`;
    case 'range': return `\\left[${L(a.a)}${a.a2 ? ',' + L(a.a2) + ',' : ''}...${L(a.b)}\\right]`;
    case 'tuple': return `\\left(${a.items.map(L).join(',')}\\right)`;
    case 'cmp': return a.items.map(L).reduce((s, x, i) => s + OPL[a.ops[i - 1]] + x);
    case 'deriv': case 'nd': return `\\frac{d}{d${symLatex(a.v)}}\\left(${L(a.a)}\\right)`;
    case 'integral': return a.lo && a.hi ? `\\int_{${L(a.lo)}}^{${L(a.hi)}}${L(a.body)}d${symLatex(a.v)}` : `\\int ${L(a.body)}d${symLatex(a.v)}`;
    case 'sum': return `\\${a.prod ? 'prod' : 'sum'}_{${symLatex(a.v)}=${L(a.lo)}}^{${L(a.hi)}}\\left(${L(a.body)}\\right)`;
    case 'index': return `${L(a.a)}\\left[${a.i && a.i.t === 'cmp' ? astLatex(a.i) : L(a.i)}\\right]`;
    case 'member': return `${L(a.a)}.${a.m}`;
    case 'method': return `${L(a.a)}.\\operatorname{${a.m}}\\left(${a.args.map(L).join(',')}\\right)`;
    case 'matrix': return `\\left[${(a.rows || []).map(r => `\\left[${r.map(L).join(',')}\\right]`).join(',')}\\right]`;
    case 'angk': return '1';
  }
  try { return latexI(fromAst(a)); } catch (err) { return ''; }
}

/* ======================= exact numbers ======================= */
function ratApprox(x, maxQ, tol = 1e-12) {
  if (!Number.isFinite(x)) return null;
  const sg = x < 0 ? -1 : 1; let y = Math.abs(x);
  let h0 = 0, h1 = 1, k0 = 1, k1 = 0, r = y;
  for (let i = 0; i < 64; i++) {
    const a = Math.floor(r);
    const h2 = a * h1 + h0, k2 = a * k1 + k0;
    if (k2 > maxQ) break;
    h0 = h1; h1 = h2; k0 = k1; k1 = k2;
    if (Math.abs(y - h1 / k1) <= tol * Math.max(1, y)) return { p: sg * h1, q: k1 };
    const f = r - a; if (f < 1e-16) break; r = 1 / f;
  }
  if (k1 && Math.abs(y - h1 / k1) <= tol * Math.max(1, y)) return { p: sg * h1, q: k1 };
  return null;
}
function fmtRat(p, q) { if (q === 1) return String(p); return `${p < 0 ? '-' : ''}\\frac{${Math.abs(p)}}{${q}}`; }
function fmtCoef(p, q, c) { // (p/q)·c with constant latex c
  const sg = p < 0 ? '-' : ''; const ap = Math.abs(p);
  const top = ap === 1 ? c : `${ap}${c}`;
  return q === 1 ? sg + top : `${sg}\\frac{${top}}{${q}}`;
}
const SQUAREFREE = []; for (let n = 2; n <= 100; n++) { let ok = true; for (let p = 2; p * p <= n; p++) if (n % (p * p) === 0) ok = false; if (ok) SQUAREFREE.push(n); }
const CONSTS = [
  [Math.PI, '\\pi'], [Math.PI ** 2, '\\pi^{2}'], [Math.PI ** 3, '\\pi^{3}'], [Math.E, 'e'], [Math.E ** 2, 'e^{2}'],
  [Math.LN2, '\\ln\\left(2\\right)'], [Math.log(3), '\\ln\\left(3\\right)'], [Math.sqrt(Math.PI), '\\sqrt{\\pi}'],
];
function exactNumber(x) {
  if (typeof x !== 'number' || !Number.isFinite(x)) return null;
  if (Math.abs(x) < 1e-14) return '0';
  const close = (a, b) => Math.abs(a - b) <= 1e-10 * Math.max(1, Math.abs(a));
  const r0 = ratApprox(x, 10000); if (r0 && close(x, r0.p / r0.q)) return fmtRat(r0.p, r0.q);
  for (const [c, l] of CONSTS) { const r = ratApprox(x / c, 1000); if (r && Math.abs(r.p) <= 1e5 && close(x, r.p / r.q * c)) return fmtCoef(r.p, r.q, l); }
  { const r = ratApprox(x * Math.PI, 1000); if (r && Math.abs(r.p) <= 1e5 && close(x, r.p / r.q / Math.PI)) return `${r.p < 0 ? '-' : ''}\\frac{${Math.abs(r.p)}}{${r.q === 1 ? '' : r.q}\\pi}`; }
  for (const n of SQUAREFREE) { const s = Math.sqrt(n); const r = ratApprox(x / s, 1000); if (r && Math.abs(r.p) <= 1e5 && close(x, r.p / r.q * s)) return fmtCoef(r.p, r.q, `\\sqrt{${n}}`); }
  for (const n of SQUAREFREE.filter(n => n <= 30)) {
    const s = Math.sqrt(n);
    for (let c = 1; c <= 12; c++) for (let b = -6; b <= 6; b++) {
      if (!b) continue;
      const a = c * x - b * s, ar = Math.round(a);
      if (Math.abs(a - ar) < 1e-9 && Math.abs(ar) <= 1000 && ar !== 0) {
        const g = igcd(igcd(Math.abs(ar), Math.abs(b)), c); const A = ar / g, B = b / g, C = c / g;
        const bs = `${Math.abs(B) === 1 ? '' : Math.abs(B)}\\sqrt{${n}}`;
        const numr = `${A}${B < 0 ? '-' : '+'}${bs}`;
        return C === 1 ? numr : `\\frac{${numr}}{${C}}`;
      }
    }
  }
  return null;
}
function fraction(x) {
  if (typeof x !== 'number' || !Number.isFinite(x)) return null;
  const r = ratApprox(x, 1e6, 4e-15); if (!r) return null;
  if (Math.abs(x - r.p / r.q) > 4e-15 * Math.max(1, Math.abs(x))) return null;
  return fmtRat(r.p, r.q);
}

/* ======================= public API ======================= */
const safe = (f, fallback) => (...a) => { try { const r = f(...a); return r === undefined ? fallback : r; } catch (err) { return fallback; } };
function isExactI(e) {
  switch (e.k) {
    case 'N': return true; case 'F': return false; case 'S': return e.n === 'pi' || e.n === 'e';
    case 'A': case 'M': return e.t.every(isExactI);
    case 'P': return isExactI(e.b) && isExactI(e.e);
    case 'Fn': return !e.user && e.a.every(isExactI);
  }
  return false;
}
function evalAst(ast) { try { const S0 = GE.S; const sv = { ...S0 }; S0.x = S0.y = S0.t = S0.r = S0.theta = NaN; const v = GE.compile(ast)(S0, []); Object.assign(S0, sv); return v; } catch (err) { return NaN; } }
const API = {
  simplify: safe(ast => toAst(cancelPass(simp(fromAst(ast)))), null),
  expand: safe(ast => toAst(expandI(fromAst(ast))), null),
  factor: safe(ast => toAst(factorI(fromAst(ast))), null),
  derivative: safe((ast, v = 'x', k = 1) => { let a = ast; for (let i = 0; i < k; i++) a = toAst(simp(fromAst(GE.D(a, v)))); return a; }, null),
  integrate: safe((ast, v = 'x') => { uCount = 0; const r = integ(fromAst(ast), v); return r ? toAst(r) : null; }, null),
  toLatex: safe(ast => latexI(fromAst(ast)), ''),
  exactNumber: safe(exactNumber, null),
  fraction: safe(fraction, null),
  isConstant: safe((ast, vars = ['x', 'y', 't', 'theta', 'r']) => { const fv = GE.freeVars(ast).vars; return !vars.some(v => fv.has(v)); }, false),
  evalExact: safe(ast => {
    const value = evalAst(ast);
    const s = simp(fromAst(ast));
    if (isExactI(s)) return { latex: latexI(s), value };
    return { latex: typeof value === 'number' ? exactNumber(value) : null, value };
  }, { latex: null, value: NaN }),
  // internal helpers exposed for the app/tests
  _: { fromAst, toAst, simp, key, expandI, latexI, integ, factorI },
};
root.GCAS = API;
if (typeof module !== 'undefined') module.exports = API;
})(typeof window !== 'undefined' ? window : globalThis);
