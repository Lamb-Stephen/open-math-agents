# A114698 from the matrix

[OEIS A114698](https://oeis.org/A114698) defines the trace of the inverse cube of the matrix with one-based entries min(i,j). See also [Barbero (2014)](https://cs.uwaterloo.ca/journals/JIS/VOL17/Barbero/barbero15.pdf), p. 5, which identifies the related array column and records the linear formula. The goal here is a direct Lean proof from the matrix. The entry and the earlier formalization already give the formula. Compare [the prior statement](https://github.com/lefttosolve2/open-math-agents/pull/26113), [proof](https://github.com/lefttosolve2/open-math-agents/pull/30005) and [shorter proof](https://github.com/lefttosolve2/open-math-agents/pull/74273). The coefficient calculation adapts that last approach.

MinMat.M uses zero-based Fin indices, so its entries are 1 + min(i,j) in ℚ. MinMat.inverse proves that the inverse is tridiagonal, with −1 next to the diagonal and diagonal 2 except for the final 1. Square computes the needed entries of its square. Cube gives each diagonal entry of the cube for n ≥ 2. Start at 20 and subtract 6 at the first position, 1 at the penultimate position and 15 at the last. These corrections add even when the first and penultimate positions agree.

MinMat.total gives 20n − 22. Solution treats the one-dimensional case separately and derives Jeffery’s generating function using a(k) = trace of the inverse cube in dimension k+1. MinMat.main also proves the recurrence for k ≥ 3 and refutes it at k = 2, where 38 differs from 35.

Use Lean 4.33.1 and the mathlib revision pinned in lakefile.toml. Run `lake update`, `lake exe cache get` and `lake env bash verify.sh`. Solution.lean prints the axiom dependencies.
