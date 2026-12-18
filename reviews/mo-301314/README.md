# Exact box bounds for the ReLU commutator

[MathOverflow 301314](https://mathoverflow.net/questions/301314). Let U be real rectangular and X have compatible dimensions. The commutator is ReLU(UX)−U ReLU(X). As in [PR 73960](https://github.com/lefttosolve2/open-math-agents/pull/73960) by @marcusbuffett, each entry is the negative minimum of the two signed projections of the input column's positive and negative parts. Row.lean rederives this identity from the sums. Relu.kernel records the corresponding zero test.

Fix nonnegative bounds b, allowing |Xᵢⱼ| ≤ bᵢ. For row u of U the largest possible output entry is loss = Σ max(−uᵢ,0)bᵢ. Its smallest possible value is −best, where best is the largest possible smaller pile when dividing the weights max(uᵢ,0)bᵢ into two piles. The largest absolute entry over all inputs is the largest of these two nonnegative quantities across all rows. Setting every bᵢ=1 gives the exact maximum on the unit ball for the entrywise maximum norm.

The positive endpoint uses only negative coefficients. The negative endpoint ignores negative coefficients and takes opposite signs on the two piles. These witnesses can be repeated in every column. Different output rows can require different inputs.

Relu.extrema and Relu.sharp prove the per-entry results. Relu.main handles the maximum norm for nonempty output matrices. Relu.commute proves that U commutes with ReLU on every input precisely when each row is nonnegative with at most one nonzero entry, assuming a positive column count.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh`.
