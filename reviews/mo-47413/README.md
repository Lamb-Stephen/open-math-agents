# A deletion and contraction polynomial for cyclic packings

[MO 47413](https://mathoverflow.net/questions/47413) asks for the polynomial counting placements of n pairs at distances 1 through n. The setting differs from the author's [generic packings](https://arxiv.org/abs/1011.0975). Additive coincidences between the distances are allowed.

## Formula

Start with n active labels and give label i the two sites (i,0) and (i,i), using one-based distances. A site (i,a) denotes x_i+a modulo N. Make a list with the four endpoint comparisons for each unordered pair of distinct labels. Process the list recursively.

1. With no tests left return X to the number of active labels.
2. Pop a test between (i,a) and (j,b). If i=j, return zero when a=b and otherwise continue with the remaining tests.
3. If i≠j, compute the polynomial for the remaining tests and subtract the polynomial after the following simultaneous substitutions. Replace (i,r) by (i,r+b) and (j,r) by (i,r+a) everywhere. Remove j from the active labels.

The rule uses only integer offsets and polynomial operations. It can be exponential in the number of comparisons. It does not require interpolation, prior counts or a modulus as input.

## Why the threshold suffices

The subtracted assignments are exactly those with x_i+a=x_j+b. Their merged coordinate is x_i−b=x_j−a, giving a reversible change of variables. Initially each label has width its distance. A merge gives the surviving label the sum of the two widths, which still bounds each of its offsets. Total width stays equal to n(n+1)/2, strictly below N, so same-label equality is ordinary offset equality at every stage.

## Lean statements

* Pack.main evaluates Pack.answer at any N above the threshold and identifies it with the count of assignments in (ZMod N)^n having an injective endpoint map on Fin n × Bool. Label index i in Lean has distance i.val+1.
* Pack.polynomial proves the recurrence for general valid sites and tests.
* Pack.leading and Pack.coefficient give a monic polynomial of degree n with coefficient −4 choose(n,2) at degree n−1 for n positive. For each first collision, no distinct remaining test becomes an identical pair immediately. Each contraction therefore contributes exactly one to the subtracted leading coefficient. This corrects the −2n expression in the question.

## Verification

Lean 4.33.1 with the pinned mathlib version. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. See Solution.lean for the axiom reports.
