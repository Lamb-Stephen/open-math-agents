# A368773 from the defining triangle

This Lean 4.33.1 proof starts with the two sums of [A059450](https://oeis.org/A059450). Anti.a is precisely the Maple antidiagonal sum in [A368773](https://oeis.org/A368773). Anti.main proves the normalized radical generating function (after clearing the denominator) and R. J. Mathar's recurrence for n ≥ 4.

Michael Somos recorded the bivariate formula on A059450. See also [Baril and Ramírez](https://arxiv.org/abs/2511.13446) and the generating function on A368773. The differential equation and final coefficient extraction follow the approach of [the existing Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/9167) (Apache 2.0, modified here to use B = 1−X+4XH and direct differentiation of the squared relation).

## From the sums to the radical

* Triangle proves the local recurrence and its exceptional boundary rules from the two sums.
* Gap puts entries on n−k=d into F d with weight X^(n+k).
* Moment doubles these series and removes one constant term at d=0. The determinant y(d)y(d+2)−y(d+1)² is independent of d, and vanishes since its order tends to infinity. Combining this with the boundary rule gives 4X²F(0)²−(1+3X²)F(0)+1=0.
* Total sums the finitely many diagonals relevant to each coefficient. The telescoping identity gives (1−3X)H=1−2XF(0) for H the generating function of the antidiagonal sums.
* Radical and Solution obtain the square root and recurrence.

Use the pinned mathlib revision in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints the axioms.
