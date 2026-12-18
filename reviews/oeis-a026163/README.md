# A026163 from Kimberling's array

[OEIS A026163](https://oeis.org/A026163) is the sum of T(k,k−1) for 1 ≤ k ≤ n in [A026148](https://oeis.org/A026148). Rows.main proves Mark van Hoeij's radical generating function with the offset specified below, and R. J. Mathar's recurrence for all n ≥ 5. This covers the generating function and recurrence. The separate hypergeometric expression is outside this theorem.

## Argument

1. Rows stores row n+2 from right to left. Its seed is 1,1,2,1,1. Rows.left, middle and right prove the array rules in the original orientation, including the special final entry. Rows.a is the sum in the entry.
2. In Diagonals, F(d+1) collects entries at distance d from the right endpoint. The increments of the sum use F(4). The series H = mk a has zero constant coefficient, so H is X times the generating function starting with a(1) as constant term.
3. Root constructs q = X(1+q+q²) using the normalized square root of 1−2X−3X². The differences X F(d+1)−qX F(d) satisfy a first-order recurrence. Beyond the five seed entries they vanish by divisibility by every power of X.
4. Series eliminates the remaining differences and gives the radical formula after clearing the denominator. Solution derives the recurrence via differentiation, adapting the differential elimination and coefficient extraction of [caa1982, #37714](https://github.com/lefttosolve2/open-math-agents/pull/37714), Apache 2.0, to this proof of the generating function.

## Verification

With Lean 4.33.1 and the pinned mathlib in lakefile.toml, run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. The final module prints the axioms.
