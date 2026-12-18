# Infinite upper triangular series and prescribed initial values

[MO 427663](https://mathoverflow.net/questions/427663) asks about complex sequences satisfying a_n = Σ c(m,n) a_(m+n). The proofs use HasSum, which establishes convergence. For the binomial examples the constructed series converge absolutely. For the undecidability result every row is finite.

## What the theorems give

* SeriesProblem.main proves that for c(m,n) = choose(m+n,m), **every finite prefix** extends to an infinite solution. In particular the solution space is infinite-dimensional and no finite prefix determines a solution.
* SeriesProblem.strict gives the same conclusion after replacing the diagonal by zero. This also shows that the absence of 1 on the diagonal alone cannot guarantee uniqueness up to scale among arbitrary sequences.
* SeriesProblem.undecidable rules out a uniform algorithm deciding whether only the zero solution exists. Even the restricted family with primitive recursive zero-or-one first superdiagonal and all other entries zero suffices.

## Construction and reduction

The sequence z^n/n! is an eigenvector with eigenvalue exp(z). For a prefix of length r use r frequencies w + 2πik, 0 ≤ k < r. The matrix of prefix values becomes a transposed Vandermonde matrix after scaling by the row factorials. The proof constructs the weights with its inverse. Take w = 0 for the binomial matrix or w = log 2 to subtract the identity and retain eigenvalue 1.

For a program c and input 0 set a_n = a_(n+1) if evaluation has not yet succeeded by step n, otherwise set a_n = 0. The bounded test is primitive recursive jointly in c and n. If evaluation succeeds then all later terms vanish and so do all earlier ones. If it never succeeds, the constant sequence 1 works. This reduces Mathlib's halting problem to the zero-only predicate.

This addresses a precise computational obstruction in the general question. It does not classify every binomial fixed point or exclude implicit symbolic descriptions of general solution spaces.

## Verification

Lean 4.33.1 and pinned mathlib. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean includes the axiom reports.
