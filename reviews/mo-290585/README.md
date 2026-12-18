# All closing matrices under arbitrary positive diagonal scalings

[MathOverflow 290585](https://mathoverflow.net/questions/290585). This builds on the path criterion in [Left to Solve PR 60209](https://github.com/lefttosolve2/open-math-agents/pull/60209) by @marcusbuffett. The proofs here are independent, using strictly positive coordinate separation, actual matrix products, and signs propagated layer by layer.

Chain.start U represents the initial matrix U. Chain.step t W appends a freely chosen strictly positive diagonal D and the next fixed rectangular matrix W. products t is the resulting family of matrix products. works t C appends one last arbitrary positive diagonal and C, requiring a nonnegative quadratic form on every real vector. Start with the identity when the first factor is diagonal. For the shorter W D C question start at W.

The sets marks use only the fixed matrices. Start with the nonzero columns of U, one set per index. At an edge of positive weight send the same vectors forward. At a negative weight send their negatives. Ignore zero weights and merge by union. Every set uses at most the original columns and their negatives.

Closing.main classifies all valid C independently row by row. An empty set allows any row. A nonempty set contained in one positive ray allows exactly the closed ray. Otherwise only the zero row works. Closing.one spells out the single diagonal case. Closing.transpose_fails shows the transpose suggestion can fail for a leading diagonal even with W a column of ones.

The source uses inconsistent layer indices. The inductive type permits any finite number of compatible rectangular factors, with no dimension restriction. Positivity is required for the diagonal entries. The quadratic form is nonnegative as requested.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh` to check all modules.
