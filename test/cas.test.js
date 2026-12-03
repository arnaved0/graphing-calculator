// node test/cas.test.js
const assert = require('assert');
const E = require('../src/engine.js');
const C = require('../src/cas.js');
let pass = 0, fail = 0;
function t(name, f) { try { f(); pass++; } catch (e) { fail++; console.log('FAIL', name, '\n   ', e.message.split('\n')[0]); } }
const P = l => E.parse(l, new Set(['f', 'g']));
function ev(ast, x = 0.7, extra = {}) { Object.assign(E.S, { x, y: NaN, t: NaN, r: NaN, theta: NaN }, extra); const v = E.compile(ast)(E.S, []); return v; }
const near = (a, b, tol = 1e-7) => Math.abs(a - b) <= tol * Math.max(1, Math.abs(a), Math.abs(b));
const L = a => C.toLatex(a);
const XS = [0.3, 0.7, 1.3, 2.1, 2.9];

/* ---------- simplify ---------- */
const simpCases = [
  ['2x+3x', '5x'], ['x\\cdot x', 'x^{2}'], ['x^2x^3', 'x^{5}'], ['\\frac{x}{x}', '1'], ['\\frac{1}{3}+\\frac{1}{6}', '\\frac{1}{2}'],
  ['\\ln\\left(e^{x}\\right)', 'x'], ['e^{\\ln\\left(x\\right)}', 'x'], ['\\sin^{2}\\left(x\\right)+\\cos^{2}\\left(x\\right)', '1'],
  ['\\sqrt{8}', '2\\sqrt{2}'], ['x^{0}', '1'], ['0\\cdot\\sin\\left(x\\right)', '0'], ['-\\left(-x\\right)', 'x'],
  ['3+x^2-1+2x+x^2', '2x^{2}+2x+2'], ['\\frac{6x}{4}', '\\frac{3x}{2}'], ['\\sqrt{\\frac{1}{4}}', '\\frac{1}{2}'],
  ['\\sin\\left(\\frac{\\pi}{6}\\right)', '\\frac{1}{2}'], ['\\cos\\left(\\pi\\right)', '-1'], ['\\sqrt{12}\\sqrt{3}', '6'],
  ['2\\sin^{2}\\left(x\\right)+2\\cos^{2}\\left(x\\right)', '2'], ['x-x', '0'], ['\\left(x^{2}\\right)^{3}', 'x^{6}'],
];
for (const [inp, want] of simpCases) t('simplify ' + inp, () => assert.strictEqual(L(C.simplify(P(inp))), want));
t('simplify keeps values', () => {
  for (const l of ['\\frac{x^2+2x}{x}', '\\sin\\left(-x\\right)+\\cos\\left(-2x\\right)', '\\left(x+1\\right)^{2}\\left(x+1\\right)', 'e^{2\\ln\\left(x\\right)}', '\\frac{\\sqrt{2}}{\\sqrt{8}}x']) {
    const a = P(l), s = C.simplify(a); for (const x of XS) assert.ok(near(ev(a, x), ev(s, x)), l + ' at ' + x + ': ' + L(s));
  }
});
t('sqrt rationalize', () => assert.strictEqual(L(C.simplify(P('\\frac{1}{\\sqrt{2}}'))), '\\frac{\\sqrt{2}}{2}'));

/* ---------- derivatives ---------- */
t('20th derivative e^x sin x fast & small', () => {
  const t0 = Date.now(); const d = C.derivative(P('e^{x}\\sin\\left(x\\right)'), 'x', 20); const ms = Date.now() - t0;
  assert.ok(ms < 200, 'took ' + ms + 'ms'); const l = L(d); assert.ok(l.length < 60, l);
  // d^20/dx^20 e^x sin x = 2^10 e^x sin(x + 20π/4) = 1024 e^x sin x  (since 20π/4 = 5π → -sin)… check numerically
  for (const x of XS) assert.ok(near(ev(d, x), Math.pow(2, 10) * Math.exp(x) * Math.sin(x + 20 * Math.PI / 4)), 'x=' + x);
});
const dCases = [
  ['x^3\\sin\\left(x\\right)', x => 3 * x * x * Math.sin(x) + x ** 3 * Math.cos(x)],
  ['\\ln\\left(x^2+1\\right)', x => 2 * x / (x * x + 1)],
  ['\\frac{x}{x+1}', x => 1 / (x + 1) ** 2],
  ['\\tan\\left(x\\right)', x => 1 / Math.cos(x) ** 2],
  ['\\sqrt{x}', x => 0.5 / Math.sqrt(x)],
  ['e^{x^2}', x => 2 * x * Math.exp(x * x)],
  ['\\arctan\\left(2x\\right)', x => 2 / (1 + 4 * x * x)],
];
for (const [l, f] of dCases) t('derivative ' + l, () => { const d = C.derivative(P(l), 'x'); for (const x of XS) assert.ok(near(ev(d, x), f(x)), L(d) + ' at ' + x); });
t('derivative latex', () => assert.strictEqual(L(C.derivative(P('x^3+2x'), 'x')), '3x^{2}+2'));
t('3rd derivative of x^5', () => assert.strictEqual(L(C.derivative(P('x^5'), 'x', 3)), '60x^{2}'));
t('taylor-style derivatives of sin', () => { for (let k = 0; k < 8; k++) { const d = C.derivative(P('\\sin\\left(x\\right)'), 'x', k); assert.ok(L(d).length < 25, L(d)); } });

/* ---------- integrals ---------- */
const iCases = [
  'x^3+2x-1', '\\frac{1}{x}', '\\frac{1}{2x+3}', 'e^{3x+1}', '2^{x}', '\\sin\\left(2x\\right)', '\\cos\\left(3x-1\\right)', '\\tan\\left(x\\right)',
  '\\sec^{2}\\left(x\\right)', '\\csc^{2}\\left(x\\right)', '\\sec\\left(x\\right)\\tan\\left(x\\right)', '\\csc\\left(x\\right)\\cot\\left(x\\right)',
  '\\sinh\\left(x\\right)', '\\cosh\\left(2x\\right)', '\\frac{1}{x^2+4}', '\\frac{1}{\\sqrt{9-x^2}}', '\\ln\\left(x\\right)', 'x^2e^{2x}', 'x\\sin\\left(x\\right)',
  'x^{3}\\cos\\left(2x\\right)', 'e^{x}\\sin\\left(2x\\right)', 'e^{2x}\\cos\\left(x\\right)', '2xe^{x^2}', 'x\\left(x^2+1\\right)^{3}', '\\frac{2x}{x^2+1}',
  '\\sin^{2}\\left(x\\right)\\cos\\left(x\\right)', '\\frac{\\ln\\left(x\\right)}{x}', '\\frac{1}{\\left(x-1\\right)\\left(x+2\\right)}', '\\frac{3x+5}{x^2+3x+2}',
  '\\sin^{2}\\left(x\\right)', '\\cos^{2}\\left(3x\\right)', 'x\\ln\\left(x\\right)', '\\sqrt{x}', '\\frac{1}{x^{2}}', '\\frac{x^3+1}{x-2}', '\\frac{x+1}{x^2+2x+5}',
  '\\cos\\left(x\\right)e^{\\sin\\left(x\\right)}', '\\frac{1}{\\sqrt{x^2+1}}', '\\arctan\\left(x\\right)', '\\left(2x+1\\right)^{5}', '\\frac{1}{x^3-x}',
];
for (const l of iCases) t('integrate ' + l, () => {
  const a = P(l), F = C.integrate(a, 'x');
  assert.ok(F, 'no antiderivative');
  const dF = E.D(F, 'x');
  for (const x of XS) { const want = ev(a, x), got = ev(dF, x); if (!Number.isFinite(want)) continue; assert.ok(near(want, got, 1e-6), `${L(F)} : at ${x} want ${want} got ${got}`); }
});
t('integral latex x^2', () => assert.strictEqual(L(C.integrate(P('x^2'), 'x')), '\\frac{x^{3}}{3}'));
t('integral 1/x latex', () => assert.strictEqual(L(C.integrate(P('\\frac{1}{x}'), 'x')), '\\ln\\left(\\left|x\\right|\\right)'));
t('integrate unsupported -> null', () => assert.strictEqual(C.integrate(P('e^{x^2}'), 'x'), null));

/* ---------- expand / factor ---------- */
t('expand', () => assert.strictEqual(L(C.expand(P('\\left(x+1\\right)^{3}'))), 'x^{3}+3x^{2}+3x+1'));
t('expand product', () => assert.strictEqual(L(C.expand(P('\\left(x-2\\right)\\left(x+3\\right)'))), 'x^{2}+x-6'));
t('factor quadratic', () => { const f = C.factor(P('x^2+x-6')); const l = L(f); assert.ok(/x-2/.test(l) && /x\+3/.test(l), l); for (const x of XS) assert.ok(near(ev(f, x), x * x + x - 6)); });
t('factor repeated', () => { const f = C.factor(P('x^3-3x^2+3x-1')); assert.strictEqual(L(f), '\\left(x-1\\right)^{3}'); });
t('factor rational root', () => { const f = C.factor(P('2x^2-x-1')); for (const x of XS) assert.ok(near(ev(f, x), 2 * x * x - x - 1), L(f)); });
t('factor common', () => { const f = C.factor(P('6x^3+4x^2')); for (const x of XS) assert.ok(near(ev(f, x), 6 * x ** 3 + 4 * x * x)); assert.ok(L(f).startsWith('2x^{2}'), L(f)); });

/* ---------- exact numbers ---------- */
const ex = [[1 / 3, '\\frac{1}{3}'], [-0.75, '-\\frac{3}{4}'], [Math.PI ** 2 / 6, '\\frac{\\pi^{2}}{6}'], [2 * Math.SQRT2, '2\\sqrt{2}'], [Math.sqrt(3) / 2, '\\frac{\\sqrt{3}}{2}'],
  [3 * Math.PI / 4, '\\frac{3\\pi}{4}'], [Math.E, 'e'], [Math.LN2, '\\ln\\left(2\\right)'], [5, '5'], [(1 + Math.sqrt(5)) / 2, '\\frac{1+\\sqrt{5}}{2}'], [Math.sqrt(Math.PI), '\\sqrt{\\pi}'], [1 / Math.PI, '\\frac{1}{\\pi}'], [-Math.PI / 2, '-\\frac{\\pi}{2}']];
for (const [x, want] of ex) t('exactNumber ' + want, () => assert.strictEqual(C.exactNumber(x), want));
t('exactNumber none', () => assert.strictEqual(C.exactNumber(1.2345678912345), null));
t('fraction', () => { assert.strictEqual(C.fraction(0.1 + 0.2), '\\frac{3}{10}'); assert.strictEqual(C.fraction(355 / 113), '\\frac{355}{113}'); assert.strictEqual(C.fraction(Math.PI), null); assert.strictEqual(C.fraction(-2), '-2'); });

/* ---------- evalExact ---------- */
const ee = [['\\frac{1}{3}+\\frac{1}{6}', '\\frac{1}{2}'], ['\\sqrt{8}', '2\\sqrt{2}'], ['\\sin\\left(\\frac{\\pi}{6}\\right)', '\\frac{1}{2}'], ['\\cos\\left(\\frac{\\pi}{4}\\right)', '\\frac{\\sqrt{2}}{2}'],
  ['\\arctan\\left(1\\right)', '\\frac{\\pi}{4}'], ['\\ln\\left(e^{3}\\right)', '3'], ['\\int_{0}^{1}x^2dx', '\\frac{1}{3}'], ['\\sum_{n=1}^{4}\\frac{1}{n}', '\\frac{25}{12}']];
for (const [l, want] of ee) t('evalExact ' + l, () => { const r = C.evalExact(P(l)); assert.strictEqual(r.latex, want); });
t('simplify evaluates d/dx', () => assert.strictEqual(L(C.simplify(P('\\frac{d}{dx}\\left(x^{3}+x\\right)'))), '3x^{2}+1'));
t('simplify indefinite integral node', () => { const a = { t: 'integral', v: 'x', lo: null, hi: null, body: P('2x') }; assert.strictEqual(L(C.simplify(a)), 'x^{2}'); });
t('simplify deriv with numeric ord', () => { const a = { t: 'deriv', v: 'x', a: P('x^{4}'), ord: { t: 'num', v: 2, s: '2' } }; assert.strictEqual(L(C.simplify(a)), '12x^{2}'); });
for (const [inp, want] of [['\\frac{x^2-1}{x-1}', 'x+1'], ['\\frac{x^2-5x+6}{x-2}', 'x-3'], ['\\frac{x^3-x}{x^2+x}', 'x-1'], ['\\frac{2x+2}{4x+4}', '\\frac{1}{2}'], ['\\frac{1}{x-1}-\\frac{1}{x+1}', '\\frac{2}{x^{2}-1}'], ['\\frac{x}{x+1}+\\frac{1}{x+1}', '1']])
  t('cancel ' + inp, () => assert.strictEqual(L(C.simplify(P(inp))), want));
t('cancel leaves simple sums alone', () => assert.strictEqual(L(C.simplify(P('x+\\frac{1}{x}'))), 'x+\\frac{1}{x}'));
t('cancel no common factor', () => { const s = L(C.simplify(P('\\frac{x+2}{x^2+1}'))); assert.strictEqual(s, '\\frac{x+2}{x^{2}+1}'); });
t('isConstant', () => { assert.strictEqual(C.isConstant(P('2+\\pi')), true); assert.strictEqual(C.isConstant(P('x+1')), false); });

/* ---------- toLatex round trips ---------- */
const rt = ['\\frac{x^{2}+1}{x-3}', '-\\sin\\left(2x\\right)', '2\\cdot 3^{x}', '\\sqrt[3]{x+1}', '\\left|x-2\\right|', 'e^{-x^{2}}', '\\log_{2}\\left(x\\right)', 'x^{-2}', '\\frac{-x}{2}', '\\pi x', '\\operatorname{sech}\\left(x\\right)', '\\sin^{2}\\left(x\\right)', 'a_{1}x+\\theta', '\\left(x+1\\right)!', '\\frac{1}{\\left(x+1\\right)^{2}}', '-\\frac{1}{2}+x', '\\arcsin\\left(\\frac{x}{2}\\right)'];
for (const l of rt) t('roundtrip ' + l, () => {
  const a = P(l);
  for (const form of [a, C.simplify(a)]) {
    const s = L(form); const b = P(s);
    for (const x of XS) { const extra = { theta: 0.4 }; E.G.a_1 = 1.7; const va = ev(a, x, extra), vb = ev(b, x, extra); if (!Number.isFinite(va)) continue; assert.ok(near(va, vb), `${l} -> ${s} at ${x}: ${va} vs ${vb}`); }
  }
});

/* ---------- robustness ---------- */
t('unknown nodes untouched', () => {
  const nodes = [P('\\left[1,2,3\\right]'), P('\\left\\{x<0:1,2\\right\\}'), { t: 'matrix', rows: [[{ t: 'num', v: 1 }]] }, { t: 'weird' }, null];
  for (const n of nodes) { C.simplify(n); C.toLatex(n); C.integrate(n, 'x'); C.expand(n); C.factor(n); C.derivative(n, 'x'); }
  const s = C.simplify(P('2\\cdot\\left[1,2\\right]')); assert.ok(s);
});
t('simplify user call', () => { const s = C.simplify(P('f\\left(x\\right)+f\\left(x\\right)')); assert.strictEqual(L(s), '2f\\left(x\\right)'); });
t('never throws on garbage', () => { C.exactNumber('x'); C.fraction(NaN); C.evalExact(undefined); C.toLatex(undefined); });


/* ---------- round 2: multivariate algebra ---------- */
const NUM = v => ({ t: 'num', v, s: String(v) }), INFA = { t: 'num', v: Infinity, s: '∞' }, NINFA = { t: 'num', v: -Infinity, s: '-∞' };
const ABV = { a: 1.3, b: -0.7, c: 0.4, y: 0.9 };
function evG(ast, x = 0.7, ex = {}) { Object.assign(E.G, ex); try { return ev(ast, x, ex); } finally { for (const k in ex) delete E.G[k]; } }
function evAt(ast, x = 0.7) { return evG(ast, x, ABV); }
const nval = ast => C._.numEval(C._.simp(C._.fromAst(ast)), {});
const mvCases = [
  ['expand', '\\left(a+b\\right)^{3}', 'a^{3}+3a^{2}b+3ab^{2}+b^{3}'],
  ['simplify', '\\frac{a^2-b^2}{a-b}', 'a+b'],
  ['simplify', '\\sin^{2}\\left(a\\right)+\\cos^{2}\\left(a\\right)', '1'],
  ['simplify', 'e^{\\ln\\left(ab\\right)}', 'ab'],
  ['simplify', '\\left(2a\\right)\\left(3b\\right)', '6ab'],
  ['simplify', '\\frac{a^3-b^3}{a-b}', 'a^{2}+ab+b^{2}'],
  ['simplify', '\\frac{x^2y+xy^2}{x+y}', 'xy'],
  ['factor', 'x^2-y^2', '\\left(x-y\\right)\\left(x+y\\right)'],
  ['factor', 'a^2+2ab+b^2', '\\left(a+b\\right)^{2}'],
  ['factor', 'x^2-5xy+6y^2', '\\left(x-3y\\right)\\left(x-2y\\right)'],
];
for (const [op, inp, want] of mvCases) t(`${op} ${inp}`, () => { const a = P(inp), r = C[op](a); assert.strictEqual(L(r), want); assert.ok(near(evAt(a), evAt(r), 1e-10)); });
t('multivariate ordering alphabetical then degree', () => assert.strictEqual(L(C.expand(P('\\left(b+a+c\\right)^{2}'))), 'a^{2}+2ab+2ac+b^{2}+2bc+c^{2}'));
t('f(a+b) style substitution expands', () => assert.strictEqual(L(C.expand(P('\\left(a+b\\right)^{2}+3\\left(a+b\\right)'))), 'a^{2}+2ab+b^{2}+3a+3b'));
t('3-var degree-6 polynomial under 50ms', () => {
  const a = P('\\left(x+2y-z\\right)^{6}'); const t0 = Date.now(); const ex = C.expand(a); const sm = C.simplify(ex); const dt = Date.now() - t0;
  assert.ok(dt < 50, dt + 'ms'); assert.ok(near(evG(a, 0.7, { y: 0.4, z: -0.3 }), evG(sm, 0.7, { y: 0.4, z: -0.3 }), 1e-10));
});

/* ---------- round 2: sums ---------- */
const sumCases = [ // body, lo, hi, latex, numeric value
  ['\\frac{1}{n^{4}}', 1, INFA, '\\frac{\\pi^{4}}{90}', Math.PI ** 4 / 90],
  ['\\frac{1}{n^{6}}', 1, INFA, '\\frac{\\pi^{6}}{945}', Math.PI ** 6 / 945],
  ['\\frac{1}{n^{2}}', 2, INFA, '\\frac{\\pi^{2}}{6}-1', Math.PI ** 2 / 6 - 1],
  ['\\frac{1}{n^{3}}', 1, INFA, '\\zeta\\left(3\\right)', 1.2020569031595942],
  ['\\frac{\\left(-1\\right)^{n+1}}{n}', 1, INFA, '\\ln\\left(2\\right)', Math.LN2],
  ['\\frac{\\left(-1\\right)^{n+1}}{n^{2}}', 1, INFA, '\\frac{\\pi^{2}}{12}', Math.PI ** 2 / 12],
  ['\\frac{\\left(-1\\right)^{n}}{2n+1}', 0, INFA, '\\frac{\\pi}{4}', Math.PI / 4],
  ['\\frac{1}{\\left(2n+1\\right)^{2}}', 0, INFA, '\\frac{\\pi^{2}}{8}', Math.PI ** 2 / 8],
  ['\\frac{\\left(-1\\right)^{n}}{\\left(2n+1\\right)^{2}}', 0, INFA, 'G', 0.915965594177219],
  ['\\frac{1}{2^{n}}', 0, INFA, '2', 2],
  ['\\frac{n}{2^{n}}', 1, INFA, '2', 2],
  ['\\frac{1}{n2^{n}}', 1, INFA, '\\ln\\left(2\\right)', Math.LN2],
  ['\\frac{1}{n!}', 0, INFA, 'e', Math.E],
  ['\\frac{1}{n\\left(n+1\\right)}', 1, INFA, '1', 1],
  ['\\frac{1}{n^{2}-1}', 2, INFA, '\\frac{3}{4}', 0.75],
  ['\\frac{1}{4n^{2}-1}', 1, INFA, '\\frac{1}{2}', 0.5],
  ['\\frac{1}{n^{2}}', 1, 10, '\\frac{1968329}{1270080}', 1968329 / 1270080],
];
for (const [b, lo, hi, want, v] of sumCases) t(`sum ${b} from ${lo}`, () => {
  const r = C.sumClosedForm(P(b), 'n', NUM(lo), typeof hi === 'number' ? NUM(hi) : hi); assert.strictEqual(L(r), want); assert.ok(near(nval(r), v, 1e-10), nval(r) + ' vs ' + v);
});
t('sum of x^n/n! = e^x, cos, sin series', () => {
  const cases = [['\\frac{x^{n}}{n!}', Math.exp], ['\\frac{\\left(-1\\right)^{n}x^{2n}}{\\left(2n\\right)!}', Math.cos], ['\\frac{\\left(-1\\right)^{n}x^{2n+1}}{\\left(2n+1\\right)!}', Math.sin], ['\\frac{x^{n}}{n!}', null, 1]];
  for (const [b, f, lo = 0] of cases) { const r = C.sumClosedForm(P(b), 'n', NUM(lo), INFA); assert.ok(r, b); for (const x of XS) assert.ok(near(ev(r, x), f ? f(x) : Math.exp(x) - 1, 1e-10), b + ' ' + L(r)); }
});
t('geometric with symbolic ratio and bound', () => {
  const r = C.sumClosedForm(P('r^{n}'), 'n', NUM(0), INFA); assert.ok(near(evG(r, 0, { r: 0.3 }), 1 / 0.7, 1e-10), L(r));
  const r2 = C.sumClosedForm(P('r^{n}'), 'n', NUM(0), P('N')); assert.ok(near(evG(r2, 0, { r: 0.3, N: 5 }), (1 - 0.3 ** 6) / 0.7, 1e-10), L(r2));
});
t('Faulhaber with symbolic N', () => {
  for (let p = 1; p <= 10; p++) { const r = C.sumClosedForm(P(`n^{${p}}`), 'n', NUM(1), P('N')); assert.ok(r, 'p=' + p); let s = 0; for (let n = 1; n <= 7; n++) s += n ** p; assert.ok(near(evG(r, 0, { N: 7 }), s, 1e-10), p + ': ' + L(r)); }
  assert.strictEqual(L(C.sumClosedForm(P('n^{2}'), 'n', NUM(1), P('N'))), '\\frac{N^{3}}{3}+\\frac{N^{2}}{2}+\\frac{N}{6}');
  const r = C.sumClosedForm(P('2n+1'), 'n', NUM(1), P('N')); assert.strictEqual(L(r), 'N^{2}+2N');
});
t('divergent sums give infinity', () => { assert.strictEqual(L(C.sumClosedForm(P('\\frac{1}{n}'), 'n', NUM(1), INFA)), '\\infty'); assert.strictEqual(C.sumClosedForm(P('\\frac{1}{n}'), 'n', NUM(1), INFA).v, Infinity); });
t('numeric zeta', () => { assert.ok(near(C.zeta(3), 1.2020569031595942, 1e-12)); assert.ok(near(C.zeta(2), Math.PI ** 2 / 6, 1e-12)); assert.ok(near(C.zeta(5), 1.0369277551433699, 1e-12)); });
t('unknown sums return null without throwing', () => { assert.strictEqual(C.sumClosedForm(P('\\frac{1}{n^{n}}'), 'n', NUM(1), INFA), null); assert.strictEqual(C.sumClosedForm(null, 'n', NUM(1), INFA), null); });

/* ---------- round 2: definite integrals ---------- */
const defCases = [
  ['e^{-x^{2}}', NINFA, INFA, '\\sqrt{\\pi}', Math.sqrt(Math.PI)],
  ['e^{-x^{2}}', NUM(0), INFA, '\\frac{\\sqrt{\\pi}}{2}', Math.sqrt(Math.PI) / 2],
  ['x^{3}e^{-x}', NUM(0), INFA, '6', 6],
  ['x^{2}e^{-2x}', NUM(0), INFA, '\\frac{1}{4}', 0.25],
  ['\\frac{\\sin\\left(x\\right)}{x}', NUM(0), INFA, '\\frac{\\pi}{2}', Math.PI / 2],
  ['\\ln\\left(x\\right)', NUM(0), NUM(1), '-1', -1],
  ['x^{3}\\cos\\left(x\\right)', NUM(-2), NUM(2), '0', 0],
  ['x^{2}', NUM(0), NUM(3), '9', 9],
  ['\\frac{1}{1+x^{2}}', NINFA, INFA, '\\pi', Math.PI],
  ['\\frac{1}{x^{2}}', NUM(1), INFA, '1', 1],
  ['e^{-x}', NUM(0), INFA, '1', 1],
  ['\\frac{1}{\\sqrt{x}}', NUM(0), NUM(1), '2', 2],
];
for (const [b, lo, hi, want, v] of defCases) t(`definite ${b}`, () => { const r = C.definiteIntegral(P(b), 'x', lo, hi); assert.strictEqual(L(r), want); assert.ok(near(ev(r), v, 1e-10)); });
t('definite sin over [0, pi]', () => assert.strictEqual(L(C.definiteIntegral(P('\\sin\\left(x\\right)'), 'x', NUM(0), P('\\pi'))), '2'));
t('definite with symbolic bound', () => assert.strictEqual(L(C.definiteIntegral(P('t^{2}'), 't', NUM(0), P('b'))), '\\frac{b^{3}}{3}'));
t('divergent / singular integrals', () => {
  assert.strictEqual(C.definiteIntegral(P('\\frac{1}{x}'), 'x', NUM(1), INFA).v, Infinity);
  assert.strictEqual(C.definiteIntegral(P('\\frac{1}{x}'), 'x', NUM(-1), NUM(1)), null);
  assert.strictEqual(C.definiteIntegral(P('\\tan\\left(x\\right)'), 'x', NUM(0), P('\\pi')), null);
});

/* ---------- round 2: limits ---------- */
const limCases = [
  ['\\left(1+\\frac{a}{x}\\right)^{x}', INFA, 0, 'e^{a}'],
  ['\\left(1+x\\right)^{\\frac{1}{x}}', NUM(0), 0, 'e'],
  ['\\frac{\\sin\\left(x\\right)}{x}', NUM(0), 0, '1'],
  ['\\frac{e^{x}-1}{x}', NUM(0), 0, '1'],
  ['x^{3}e^{-x}', INFA, 0, '0'],
  ['\\frac{\\ln\\left(x\\right)}{\\sqrt{x}}', INFA, 0, '0'],
  ['x^{3}-x', INFA, 0, '\\infty'],
  ['x^{3}-x', NINFA, 0, '-\\infty'],
  ['\\frac{3x^{2}+1}{2x^{2}-x}', INFA, 0, '\\frac{3}{2}'],
  ['\\frac{1}{x}', NUM(0), 1, '\\infty'],
  ['\\frac{1}{x}', NUM(0), -1, '-\\infty'],
  ['\\frac{x^{2}-1}{x-1}', NUM(1), 0, '2'],
  ['\\frac{1-\\cos\\left(x\\right)}{x^{2}}', NUM(0), 0, '\\frac{1}{2}'],
  ['x\\ln\\left(x\\right)', NUM(0), 1, '0'],
  ['x^{x}', NUM(0), 1, '1'],
  ['\\arctan\\left(x\\right)', INFA, 0, '\\frac{\\pi}{2}'],
];
for (const [b, to, side, want] of limCases) t(`limit ${b}`, () => assert.strictEqual(L(C.limit(P(b), 'x', to, side)), want));
t('two-sided limit that does not exist is null', () => assert.strictEqual(C.limit(P('\\frac{1}{x}'), 'x', NUM(0)), null));
t('limit returns infinite num node', () => assert.strictEqual(C.limit(P('x^{2}'), 'x', INFA).v, Infinity));

/* ---------- round 2: exact evaluation ---------- */
const exCases = [
  ['\\sin\\left(\\frac{\\pi}{12}\\right)', (Math.sqrt(6) - Math.sqrt(2)) / 4], ['\\cos\\left(\\frac{5\\pi}{6}\\right)', -Math.sqrt(3) / 2],
  ['\\tan\\left(\\frac{\\pi}{8}\\right)', Math.SQRT2 - 1], ['\\arctan\\left(1\\right)', Math.PI / 4], ['\\ln\\left(e^{3}\\right)', 3],
  ['\\sqrt{12}', 2 * Math.sqrt(3)], ['e^{\\ln5}', 5], ['\\left(1+\\sqrt{2}\\right)^{2}', 3 + 2 * Math.SQRT2],
  ['\\cos\\left(\\frac{\\pi}{5}\\right)', (1 + Math.sqrt(5)) / 4], ['\\sin\\left(\\frac{\\pi}{10}\\right)', (Math.sqrt(5) - 1) / 4],
  ['\\sin\\left(\\frac{\\pi}{5}\\right)', Math.sin(Math.PI / 5)], ['\\cos\\left(\\frac{\\pi}{8}\\right)', Math.cos(Math.PI / 8)],
  ['\\sum_{n=1}^{\\infty}\\frac{1}{n^{4}}', Math.PI ** 4 / 90], ['\\int_{0}^{\\infty}e^{-x^{2}}dx', Math.sqrt(Math.PI) / 2],
  ['\\lim_{x\\to\\infty}\\frac{2x+1}{x}', 2], ['\\sum_{n=1}^{\\infty}\\frac{1}{n^{3}}', 1.2020569031595942],
];
for (const [inp, v] of exCases) t('evalExact ' + inp, () => {
  const r = C.evalExact(P(inp)); assert.ok(r.latex && !/\d\.\d/.test(r.latex), r.latex);
  const back = E.parse(r.latex, new Set()); const bv = /zeta/.test(r.latex) ? C.zeta(3) : ev(back); assert.ok(near(bv, v, 1e-10), r.latex + ' = ' + bv);
});
t('evalExact specific forms', () => {
  assert.strictEqual(C.evalExact(P('\\left(1+\\sqrt{2}\\right)^{2}')).latex, '2\\sqrt{2}+3');
  assert.strictEqual(C.evalExact(P('\\tan\\left(\\frac{\\pi}{8}\\right)')).latex, '\\sqrt{2}-1');
  assert.strictEqual(C.evalExact(P('\\sum_{n=1}^{\\infty}\\frac{1}{n}')).latex, '\\infty');
});

/* ---------- round 2: exactNumber ---------- */
const exNums = [
  [Math.PI ** 4 / 90, '\\frac{\\pi^{4}}{90}'], [Math.PI * Math.sqrt(3), '\\sqrt{3}\\pi'], [Math.sqrt(2) / Math.PI, '\\frac{\\sqrt{2}}{\\pi}'],
  [1 / Math.E, '\\frac{1}{e}'], [Math.E ** Math.PI, 'e^{\\pi}'], [Math.log(7), '\\ln\\left(7\\right)'], [1.2020569031595942 / 2, '\\frac{\\zeta\\left(3\\right)}{2}'],
  [0.915965594177219, 'G'], [0.5772156649015329, '\\gamma'], [Math.PI ** 4 / 90 - 1, '\\frac{\\pi^{4}}{90}-1'], [Math.PI ** 2 / 6 - 1, '\\frac{\\pi^{2}}{6}-1'],
  [Math.PI / 4 + 0.5, '\\frac{\\pi}{4}+\\frac{1}{2}'], [(1 + Math.sqrt(5)) / 2, '\\frac{1+\\sqrt{5}}{2}'], [Math.sqrt(137), '\\sqrt{137}'],
  [Math.sqrt(Math.PI) / 2, '\\frac{\\sqrt{\\pi}}{2}'], [Math.PI ** 8 / 9450, '\\frac{\\pi^{8}}{9450}'], [Math.E ** -3, '\\frac{1}{e^{3}}'],
  [1.2345678912345, null], [1e13, null], [3e-13, null],
];
for (const [x, want] of exNums) t('exactNumber ' + x, () => assert.strictEqual(C.exactNumber(x), want));
t('20 derivatives still fast', () => { const t0 = Date.now(); C.derivative(P('\\sin\\left(x\\right)e^{x}'), 'x', 20); assert.ok(Date.now() - t0 < 200, (Date.now() - t0) + 'ms'); });
t('nothing throws on junk', () => { for (const f of ['sumClosedForm', 'definiteIntegral', 'limit']) assert.strictEqual(C[f]({ t: 'bogus' }, 'x', NUM(0), INFA), null); });
console.log(`\n${pass} passed, ${fail} failed`);
process.exit(fail ? 1 : 0);
