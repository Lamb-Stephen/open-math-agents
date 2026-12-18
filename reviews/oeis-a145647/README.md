# A145647 with an arbitrary rounding constant

[OEIS A145647](https://oeis.org/A145647) lists three conjectures by Colin Barker for first differences of [A145646](https://oeis.org/A145646). The latter gives Mathar’s rounded quadratic model and explicitly cautions about uncertainty in the physical constant. Earlier [statement](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1084) and [disproof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6374) use a particular Maple calibration and already identify the obstruction at 14.

This Lean proof allows **any real scale c** and any integer sequence w with rounding error at most half a unit about c·n². Either direction at a tie is allowed. The assumptions retain just two published wavelengths and four published differences. The result concerns this mathematical model only.

The ninth wavelength gives 81c ≥ 73812.5. Hence the fifteenth wavelength is at least 205035. The thirteenth wavelength and thirteenth gap fix the fourteenth at 178608. Thus the next gap is at least 26427. The coefficient of degree 14, complex expression and recurrence each independently predict 26426. Wave.main refutes all three separately.

Use Lean 4.33.1 with the pinned mathlib revision. Run `lake update`, `lake exe cache get` and `lake env bash verify.sh`. Solution.lean prints the axiom checks.
