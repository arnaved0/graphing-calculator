# Graphing Calculator

A Desmos-style graphing calculator built from scratch. It runs in the browser, works offline, and ships as a desktop app for Windows, macOS and Linux.

**Live:** https://arnaved0.github.io/graphing-calculator/
**Desktop apps:** see [Releases](https://github.com/arnaved0/graphing-calculator/releases/latest)

## Features

**New in v2.5:** speed. Constant parts of expressions are evaluated once, expensive and recursive functions remember results, nth-derivative lookups are cached, ∫ₐˣ curves are built incrementally, list broadcasts are shared across their curves, transforms only resample when their input changes, curves skip work off-screen, and every graph's geometry is cached per view. Domain colouring and implicit 3D surfaces draw a quick preview and sharpen in the background, 3D surfaces are only rebuilt when their inputs change, and implicit 3D surfaces build 2–5× faster.

**New in v2.4:** recursive functions — a function can call itself or another function that calls it back, e.g. f(n) = n·f(n−1) with its base case f(0) = 1 typed in the small boxes under the row (or inside the definition: f(n) = {n=0: 1, n·f(n−1)}). Results are memoised so deep or branching recursion stays fast; functions of n are graphed as stem plots and functions of x as curves.

**New in v2.3:** signals & systems for electrical engineering — unit step `u(t)`, `rect`, `tri`, `sinc`, `ramp`, `square`, `sawtooth`, `triangle`; `j` as the imaginary unit, `cis(θ)` and `phasor(V)` arrows; `x(t)=…` signals and `x(n)=…` stem plots; `fourier(x, ω)`, `ifourier(X, t)`, `conv(f, g, t)` and `fft`/`ifft` of lists; `laplace(f, s)` with an exact F(s) (polynomials, exponentials, sin/cos/sinh/cosh, steps, ramps, rect, tri and time shifts) drawn over the s-plane in 2D and 3D; `polezero(H)`, `poles(H)`, `zeros(H)`, `bodemag(H, ω)`, `bodephase(H, ω)` and `nyquist(H)`. Eight new examples cover each of these.

**New in v2.2:** complex functions in 3D — f(z) is drawn over the complex plane (x = Re z, y = Im z) with height |f|, Re f, Im f or arg f, coloured by phase.

**New in v2.1:** full CAS behaviour — letters you haven't defined give algebraic answers (f(a+b) → a²+2ab+b²+3a+3b), closed-form sums (Σ1/n⁴ = π⁴/90, Σ1/n³ = ζ(3), Faulhaber sums to N, telescoping and geometric series), exact definite integrals and limits, exact complex results (√−9+√12 = 2√3+3i), and typing shortcuts sqrt → √, inf → ∞, -> → →.

**New in v2:** limits (including at ∞ and one-sided), infinite sums and products, improper integrals; exact / fraction / decimal answers (π²/6, √π, ½…); a CAS that simplifies, expands, factors, differentiates and finds indefinite integrals and shows the formula next to the expression; nth derivatives in every notation (f′, f″, f⁽ⁿ⁾(x), dⁿ/dxⁿ) usable inside sums, e.g. Taylor series; complex numbers and complex mode with domain colouring, phase, modulus, real/imaginary and grid-map views of f(z); linear algebra (matrices, det, inverse, transpose, rref, eigenvalues, dot/cross products, vectors, and `transform(A)` to visualise a matrix); a full 3D grapher (surfaces, implicit surfaces, space curves, parametric surfaces, spherical ρ=f(θ,φ) and cylindrical r=f(θ,z) / z=f(r,θ), vectors, planes); polar grid; edit-list mode, Desmos-style settings, style menu and keypad.


- **Typeset math input** (MathQuill): `/` makes fractions, `^` exponents, `sqrt` → √, `pi` → π, `int` → ∫, `sum` → Σ. Select text and type `(` or `)` to wrap it in brackets.
- **Graph types:** `y=f(x)`, `x=f(y)`, implicit curves, inequalities (shaded, dashed when strict), polar `r=f(θ)`, parametric `(x(t), y(t))`, points, polygons.
- **Calculus:** `d/dx` (symbolic), `f'(x)`, `f''(x)`, definite integrals (including ∞ bounds), Σ sums and Π products.
- **Lists:** `[1,2,3]`, ranges `[1...10]`, indexing `L[2]`, filtering `L[L>3]`, broadcasting (`y=[1,2,3]x` draws three curves).
- **Tables:** editable data columns, computed columns, plotted points with optional lines.
- **Regression:** `y₁ ~ mx₁ + b`, or any model such as `y₁ ~ ae^{kx₁}`, with parameters, R² and r.
- **Functions:** trig, inverse and hyperbolic trig, logs with any base, nth roots, factorial, nCr, nPr, mod, gcd, lcm, round, floor, ceil, sign, abs, erf; statistics (mean, median, quartile, quantile, stdev, var, mad, cov, corr, spearman, total, length…); list operations (sort, shuffle, unique, join, random); distributions (normal, t, binomial, Poisson, uniform with `.pdf()` / `.cdf()`); geometry (distance, midpoint, polygon).
- **Interface:** sliders with play, min/max/step; "add slider" suggestions; notes (start a row with `"`); drag to reorder; style menu (colour, line style, thickness, opacity, point style, labels); trace and points of interest (intercepts, extrema, intersections); draggable points; on-screen keypad; graph settings (grid, axes, labels, window, degrees/radians, projector mode); undo/redo; save/open graph files; autosave.

## Branding (name, tab title, logo)

Everything lives in the **`brand/`** folder:

```json
// brand/brand.json
{
  "name": "de5mos",        // header text and the small footer text
  "tabTitle": "de5mos",    // browser tab / desktop window title ("<graph name> | <tabTitle>")
  "logo": "logo.svg"       // a file in brand/: .png, .svg, .jpg, .webp, .gif or .ico
}
```

To use your own logo, drop the image into `brand/` (a square PNG of 64×64 or larger looks best) and put its file name in `"logo"`. It is used both in the header and as the browser tab icon. Then rebuild (`npm run build`) or just push to GitHub: the site and desktop apps rebuild automatically.

## Develop

```bash
npm install
npm run build        # writes dist/index.html (single self-contained file)
npm start            # runs the desktop app
npm run pack:win     # / pack:mac / pack:linux
```

Pushing to `main` deploys GitHub Pages and builds the desktop apps into a release named after the `version` in package.json (bump it to publish a new release).

### macOS note
The Mac app is not notarized. The first time, right-click the app and choose **Open**. If macOS says it is damaged, run `xattr -cr "/Applications/Graphing Calculator.app"`.

Not affiliated with Desmos. MathQuill is used under the MPL 2.0.
