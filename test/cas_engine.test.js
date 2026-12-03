// Engine + CAS integration checks: exact values and algebra in undefined variables
const E = require('../src/engine.js'); E.cas = require('../src/cas.js');
let id = 1, fail = 0;
const rows = l => l.map(x => ({ id: id++, type: 'expr', latex: x }));
function check(list, idx, pred, label) {
  const R = rows(list), { results } = E.analyze(R), q = results.get(R[idx].id);
  const ok = (() => { try { return pred(q); } catch (e) { return false; } })();
  console.log((ok ? 'ok  ' : 'FAIL') + '  ' + label.padEnd(44) + ' value=' + (q.value !== undefined ? E.fmt(q.value, false) : '-') + ' exact=' + (q.exact || '-') + ' sym=' + (q.sym || '-') + (q.error ? ' err=' + q.error : ''));
  if (!ok) fail++;
}
const ex = s => q => q.exact === s, sym = s => q => q.sym === s, symHas = (...xs) => q => q.sym && xs.every(x => q.sym.includes(x));
check(['f\\left(x\\right)=x^2+3x', 'f\\left(a+b\\right)'], 1, q => q.sym && !q.error && q.symFree, 'f(a+b) algebraic');
check(['\\left(a+b\\right)^2'], 0, q => q.sym && !q.error, '(a+b)^2 algebraic');
check(['\\operatorname{expand}\\left(\\left(a+b\\right)^2\\right)'], 0, symHas('a^{2}', 'b^{2}', '2ab'), 'expand((a+b)^2)');
check(['\\frac{d}{dx}\\left(ax^2\\right)'], 0, symHas('2', 'a', 'x'), 'd/dx(ax^2) with a undefined');
check(['\\sum_{n=1}^{\\infty}\\frac{1}{n^4}'], 0, q => q.exact && q.exact.includes('\\pi^{4}') && q.exact.includes('90'), 'Σ1/n^4 = π^4/90');
check(['\\sum_{n=1}^{\\infty}\\frac{1}{n^3}'], 0, q => q.exact && q.exact.includes('zeta'), 'Σ1/n^3 = ζ(3)');
check(['\\sum_{n=0}^{\\infty}\\frac{1}{2^n}'], 0, ex('2'), 'Σ1/2^n = 2');
check(['\\int_{0}^{1}x^2dx'], 0, ex('\\frac{1}{3}'), '∫0..1 x^2 = 1/3');
check(['\\int_{0}^{\\pi}\\sin\\left(x\\right)dx'], 0, ex('2'), '∫0..π sin = 2');
check(['\\int_{0}^{1}\\frac{1}{1+x^2}dx'], 0, q => q.exact && q.exact.includes('\\pi'), '∫0..1 1/(1+x²) = π/4');
check(['\\int_{0}^{\\infty}e^{-x}dx'], 0, ex('1'), '∫0..∞ e^-x = 1');
check(['f\\left(x\\right)=x^3', "f'\\left(\\frac{1}{2}\\right)"], 1, ex('\\frac{3}{4}'), "f'(1/2) = 3/4");
check(['\\lim_{x\\to\\infty}\\left(1+\\frac{2}{x}\\right)^x'], 0, q => q.exact && q.exact.includes('e^{2}'), 'lim (1+2/x)^x = e^2');
check(['\\lim_{x\\to0}\\frac{1-\\cos\\left(x\\right)}{x^2}'], 0, ex('\\frac{1}{2}'), 'lim (1-cos x)/x^2 = 1/2');
check(['a=\\frac{1}{3}', 'a+\\frac{1}{6}'], 1, ex('\\frac{1}{2}'), 'a=1/3; a+1/6 = 1/2');
check(['\\sin\\left(\\frac{\\pi}{12}\\right)'], 0, q => q.exact && q.exact.includes('\\sqrt'), 'sin(π/12) exact radical');
check(['\\int_{0}^{1}\\ln\\left(x\\right)dx'], 0, ex('-1'), '∫0..1 ln x = -1');
check(['\\sum_{n=1}^{\\infty}\\frac{1}{n\\left(n+1\\right)}'], 0, ex('1'), 'telescoping Σ1/(n(n+1)) = 1');
check(['\\sum_{n=1}^{N}n^2'], 0, q => q.sym && q.sym.includes('N'), 'Σn^2 to N symbolic');
console.log(fail ? `${fail} failed` : 'all passed');
