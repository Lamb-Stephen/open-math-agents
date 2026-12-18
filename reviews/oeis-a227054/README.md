# A227054, all positive indices

[OEIS A227054](https://oeis.org/A227054) asks for the least positive triangular multiplier t such that nt is triangular, or zero if none exists. Tri.a uses Nat.find on the positive index k of t=T(k), where T(k)=k(k+1)/2 is strictly increasing. The OEIS comment lists conjectural zeros. The broader rule suggested in the project review, based on square roots modulo 4, breaks at 35²=1225=T(49).

## Results

* Tri.square characterizes every possible multiplier T(k) for n=m², m≥2. Write s=2k+1 and U(0)=0, U(1)=1, U(r+2)=2s U(r+1)−U(r). Then T(k) works exactly when m appears as U(r+2) for some r≥0.
* Tri.main gives an all-index finite zero test. For n≥1 a zero is equivalent to n=m² with m≥2 and no such representation with 1≤k≤m and 0≤r≤m. Tri.bound gives the explicit cutoff.
* Tri.table computes the least multiplier on all squares with 2≤m≤100. At 35 and 99 the answers are 1 and 3. For m≥6 congruent to 2 modulo 4 the answer is T(⌊m/4⌋). Otherwise it is zero.

## Proof

For fixed k, put d=m(2k+1)−(2j+1). The equation m² T(k)=T(j) becomes m²+d²−2smd=1 with 0<d<m. Vieta descent (m,d) ↦ (d,2sd−m) terminates at (1,0). Reversing all steps gives the recurrence, and the norm forces the recovered 2j+1 to be positive and odd. For nonsquares, Pell supplies a multiplier. The nonsquare construction adapts [avivorly's proof](https://github.com/lefttosolve2/open-math-agents/pull/37168) under Apache 2.0. That proof also uses descent to handle its finite range.

## Comparison to the published table

I compared square positions in the [10,000-term file](https://oeis.org/A227054/b227054.txt) retrieved 2026-12-18. These are the 24 discrepancies. In each row n T(k)=T(j). The last column is a witness and Tri.table proves minimality. This comparison does not claim to compute least multipliers at nonsquares.

```
index, published, least positive triangular multiplier, k, j
100 0 3 2 24
196 0 6 3 48
324 0 10 4 80
484 0 15 5 120
676 0 21 6 168
900 0 28 7 224
1156 0 36 8 288
1444 0 45 9 360
1764 0 55 10 440
2116 0 66 11 528
2500 0 78 12 624
2916 0 91 13 728
3364 0 105 14 840
3844 0 120 15 960
4356 0 136 16 1088
4900 0 153 17 1224
5476 0 171 18 1368
6084 0 190 19 1520
6724 0 210 20 1680
7396 0 231 21 1848
8100 0 253 22 2024
8836 0 276 23 2208
9604 0 300 24 2400
9801 0 3 2 242
```

## Verification

Lean 4.33.1 with pinned mathlib. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints the axioms.
