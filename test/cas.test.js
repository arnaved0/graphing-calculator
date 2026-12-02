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

console.log(`\n${pass} passed, ${fail} failed`);
process.exit(fail ? 1 : 0);
