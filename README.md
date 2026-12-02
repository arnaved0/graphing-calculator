# Graphing Calculator

A Desmos-style graphing calculator built from scratch. It runs in the browser, works offline, and ships as a desktop app for Windows, macOS and Linux.

**Live:** https://arnaved0.github.io/graphing-calculator/
**Desktop apps:** see [Releases](https://github.com/arnaved0/graphing-calculator/releases/latest)

## Features

- **Typeset math input** (MathQuill): `/` makes fractions, `^` exponents, `sqrt` → √, `pi` → π, `int` → ∫, `sum` → Σ. Select text and type `(` or `)` to wrap it in brackets.
- **Graph types:** `y=f(x)`, `x=f(y)`, implicit curves, inequalities (shaded, dashed when strict), polar `r=f(θ)`, parametric `(x(t), y(t))`, points, polygons.
- **Calculus:** `d/dx` (symbolic), `f'(x)`, `f''(x)`, definite integrals (including ∞ bounds), Σ sums and Π products.
- **Lists:** `[1,2,3]`, ranges `[1...10]`, indexing `L[2]`, filtering `L[L>3]`, broadcasting (`y=[1,2,3]x` draws three curves).
- **Tables:** editable data columns, computed columns, plotted points with optional lines.
- **Regression:** `y₁ ~ mx₁ + b`, or any model such as `y₁ ~ ae^{kx₁}`, with parameters, R² and r.
- **Functions:** trig, inverse and hyperbolic trig, logs with any base, nth roots, factorial, nCr, nPr, mod, gcd, lcm, round, floor, ceil, sign, abs, erf; statistics (mean, median, quartile, quantile, stdev, var, mad, cov, corr, spearman, total, length…); list operations (sort, shuffle, unique, join, random); distributions (normal, t, binomial, Poisson, uniform with `.pdf()` / `.cdf()`); geometry (distance, midpoint, polygon).
- **Interface:** sliders with play, min/max/step; "add slider" suggestions; notes (start a row with `"`); drag to reorder; style menu (colour, line style, thickness, opacity, point style, labels); trace and points of interest (intercepts, extrema, intersections); draggable points; on-screen keypad; graph settings (grid, axes, labels, window, degrees/radians, projector mode); undo/redo; save/open graph files; autosave.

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
