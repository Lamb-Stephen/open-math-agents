# A268399 from north-east lattice paths

[OEIS A268399](https://oeis.org/A268399), Ran Pan, with two recurrence conjectures of R. J. Mathar. The path statistic and its generating function appear in [Pan and Remmel](https://arxiv.org/abs/1601.07988). Prior work on the algebraic recurrences includes [iis:2611.00226](https://isitsolved.com/journal/2611.00226), the [original Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/25170) and the discussion of [issue 185000](https://github.com/lefttosolve2/open-math-agents/issues/185000). This proof derives both identities from the paths themselves.

## Statement

Below.a n is the cardinality, cast to ℚ, of the set of words with n east and n north steps and exactly four marked east steps. The starting height is x−y = 0. An east step is marked when its interior is below y = x−1, equivalently when its starting x−y is at least one. Below.main proves the printed generating function with the normalized square root, then proves both recurrences with exact ranges among indices n ≥ 5. The counts before 5 are naturally zero, so the third-order recurrence starts at 7 and the second-order recurrence at 6. Both include every index for which all referenced terms are within the published table’s domain.

## Argument

1. Paths and Split establish finiteness and a disjoint partition by the first letter. For e east and b north steps remaining, the height at the start must be b−e.
2. Diagonal collects the counts at each possible height into ordinary power series. On the negative side, f(i+1) = f(i) + X f(i+2). For the Catalan series Y, the differences g(i) = f(i+1)−Y f(i) satisfy g(i) = X Y g(i+1). Kernel proves that every g(i) vanishes by divisibility by every power of X.
3. On the positive side, each east step consumes a mark. Upper and Four eliminate the auxiliary series through four marks. The diagonal is X⁵Y⁴(5+5Y+3Y²+Y³). Substitution of S = 1−2XY gives the stated radical expression and S² = 1−4X.
4. Coeff derives the radical coefficient recursion from central binomial coefficients. Laws provides polynomial combinations of consecutive instances proving the two recurrences. Initial and Solution check the small-index exceptions.

Use Lean 4.33.1 with the pinned mathlib revision in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints the axioms.
