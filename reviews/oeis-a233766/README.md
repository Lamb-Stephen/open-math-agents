# A233766 and the Lucas digital roots

[OEIS A233766](https://oeis.org/A233766) has conflicting data. The recurrence and generating function attributed to Colin Barker use 24 terms. Gary Croft's comment says 32. This proof derives the least period and the correct generating function from the Lucas construction. Compare [the prior statement](https://github.com/lefttosolve2/open-math-agents/pull/33805) and [counterexample](https://github.com/lefttosolve2/open-math-agents/pull/38154). The discrepancy at 25 is already known.

## Convention

Term n in the Lean code is entry n+1. Select the positive integers divisible by none of 2, 3, 5 in increasing order, starting with 1. At selected index m take the decimal digital root of Lucas number L(m−1), with L(0)=2, L(1)=1. This is the ordinal convention in the examples for [A230113](https://oeis.org/A230113), and agrees with the first 24 entries. Literal zero-based L(m) would start at 1. The rational series has zero constant coefficient.

## Result

For B = [2, 9, 6, 7, 2, 9, 3, 7, 9, 7, 2, 9, 3, 2, 7, 6, 7, 9, 3, 2, 7, 9, 6, 2, 9, 2, 7, 9, 6, 7, 2, 3], the correct numerator is the sum of B[i] x^(i+1) for i=0,…,31. The denominator is 1−x^32. Truncating B to 24 entries and using Barker’s factored denominator gives the series of the repeating published data. The two sequences disagree at 66 of the 96 tabulated positions.

Index proves the selection rule using Nat.nth and Nat.count. Lucas connects the two-value digit-sum recursion to the ordinary Lucas numbers and proves a 24-step return. Block proves that 32 selected terms advance the Lucas index by 120, establishes the complete block and excludes every shorter period. Table proves the agreement with [A030133](https://oeis.org/A030133) under the stated indexing. Series and Solution establish the identities and disprove the printed generating function for the actual selection.

## Verification

Use Lean 4.33.1 and the mathlib revision in lakefile.toml. Run `lake update`, `lake exe cache get` and `lake env bash verify.sh`. Solution.lean prints axiom dependencies.
