# A227917 from actual semi-increasing binary plane trees

Lean 4.33.1. Mathlib revision in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh` to use a fresh build directory. See Solution.log for axiom checks. Apache-2.0.

[OEIS A227917](https://oeis.org/A227917), Brad R. Jones, [thesis](https://www.math.uwaterloo.ca/~kayeats/students/brad_msc.pdf), section 4.5. The finite formula is attributed to Ilya Gutkovskiy and the integral conjecture to Velin Yanev.

Plane.a is the cardinality of a set of ordered binary trees on labels 1 to n. Empty child positions are explicit. Plane.valid enforces distinctness and compares a node with every descendant whenever it has two children. The theorem Plane.main holds for every n ≥ 1.

1. Objects splits the family by root label and the subset of remaining labels on the left. For the minimum root label every subset works. For any other root only the empty set and the entire remainder work.
2. Assemble and Enumerate construct the finite families and prove disjointness, coverage and their sizes. Writing c(0)=1 for the empty tree, this gives c(n+1) = 2n c(n) + sum over 0 ≤ i ≤ n of choose(n,i)c(i)c(n−i).
3. Convolution introduces w(0,r)=1 and w(n+1,r)=2n w(n,r)+r w(n,r+1). Pascal’s rule proves that binomial convolution of the sequences with parameters r and s gives the sequence for r+s. Thus c(n)=w(n,1).
4. Weights expands w(n,r) by unsigned Stirling numbers of the first kind and rising factorials. At r=1 the latter are factorials. Plane.formula connects this expansion to the original cardinality.
5. Laplace.lean adapts [the OMA definition](https://github.com/lefttosolve2/open-math-agents/pull/36356) and [the analytic proof by eliayousf](https://github.com/lefttosolve2/open-math-agents/blob/6298e3a94089d2d7a6aeffbdd4d1d013380951a9/proofs/oeis-a227917.lean) from #40756, Apache-2.0, removing OMA wrappers and renaming the theorem. It integrates the polynomial term by term. Solution applies this result to the tree count.
