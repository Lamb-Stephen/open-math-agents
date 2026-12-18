# A192826 from the antipodal quotient of the cube

Lean 4.33.1, Mathlib pinned in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. The script uses a fresh build directory. See Solution826.log for dependencies on axioms.

## Definitions and results

[OEIS A192826](https://oeis.org/A192826) by Eric W. Weisstein. The graph and index conventions are from [Folded Cube Graph](https://mathworld.wolfram.com/FoldedCubeGraph.html) and [Molecular Topological Index](https://mathworld.wolfram.com/MolecularTopologicalIndex.html). The index sums the entries of (A + D)d, using adjacency, shortest-path distances and the degree vector. We use a simple graph, including the single edge in dimension two.

* Fold.lean splits off the first bit of an (m+1)-cube vertex. Cube.fibers proves that representatives agree exactly for equal or opposite vectors. Cube.quotient_edge proves that edges are precisely the images of single-bit changes. Both the last m individual flips and complementing all m bits are allowed. Taking a set of moves handles coincidences.
* Paths.lean defines distance by the least length of a walk. At Hamming distance k, ordinary flips cost k, while complementing and flipping the remaining bits costs 1+m−k. The minimum is attained and increases by at most one on an edge.
* BinSum.lean and MatrixSum.lean derive the distance sum T from one vertex. Pair a subset with its complement, then use Pascal to combine to the full (m+1)-cube sum. Weighting the two sides of the minimum by binomial coefficients leaves out exactly the central term after shifting indices. Thus 2T = (m+1)(2^m − choose(m,⌊m/2⌋)). Summing the matrix expression over all vertices gives Andrew Howroyd’s formula for dimension n > 2.
* Solution826.lean proves that formula as Cube.howroyd, and handles dimension two separately. Cube.main gives the value 4 there, the nonzero residual −1494421831680 at n=9, and zero for every n ≥ 10 for R. J. Mathar’s recurrence.

## Prior work and license

Apache-2.0. Algebra.lean adapts the [OMA statement](https://github.com/lefttosolve2/open-math-agents/pull/27254) and [existing algebra proof](https://github.com/lefttosolve2/open-math-agents/blob/13e842ff860a4fde31189bebdb920bc3470501a4/proofs/oeis-a192826.lean) from caa1982 (#30816) and jacksundaynature (#39679), separating the recurrence residual and dropping the OMA wrappers. That calculation starts with a formula. The other modules supply the graph derivation and transport the calculation to its molecular topological index.
