# Maximal succession runs of permutations

Lean 4.33.1, Mathlib pinned in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. This builds into a new directory. Solution.log records the axiom checks. Apache-2.0.

## Statements

[A001277](https://oeis.org/A001277) and [A001278](https://oeis.org/A001278) are columns 1 and 2 of [A136123](https://oeis.org/A136123). We use labels 0 through n−1. Adding 1 to every label preserves consecutive values and fixed points. A bond i means that the entries i and i+1 occur consecutively in that order (Runs.consecutive). Each nonempty maximal interval of bonds encodes one maximal string of at least two consecutive increasing values. Runs.one and Runs.two require the entire set of bonds to be respectively one nonempty interval or two such intervals separated by at least one missing bond.

Runs.fixed separately counts permutations for which the set of fixed points is a single nonempty interval, including singletons, as in [A177265](https://oeis.org/A177265). Runs.a001277 proves Mathar’s parity comparison for every n ≥ 2 and recurrence for n ≥ 5. Runs.a001278 proves Mathar’s order-six recurrence for n ≥ 6, using the actual zero counts below the offset 4.

## Counting proof

* Glue and Forced. Given a set of required bonds, take the largest t. Remove t+1 from the word. Reinserting it immediately after t gives the inverse and preserves all lower bonds. This also handles overlapping bonds. Induction leaves the factorial of the number of remaining labels.
* Exclusion. Forbid all the remaining potential bonds by subtraction, one at a time. Runs.fiber_size counts permutations having exactly a given bond set.
* Intervals and Two. With r labels left after gluing, encode the two runs by u < v < r and r < j < n. Their lengths in bonds are j−r and n−j. Their starting values are u and v+j−r. The representation is unique. The choices u < v give choose(r,2). One.lean treats a single interval by its length and starting value.
* Fixed. For a prescribed fixed interval, restriction to its complement gives a derangement, using Mathlib’s derangements.subtypeEquiv. Sum over possible positions of the interval.
* Solution transports the earlier algebra to these three permutation counts.

## Prior work

The two algebra calculations are adapted from open-math-agents under Apache-2.0. We removed OMA wrappers, shared the avoid definition in Exclusion.lean, adjusted imports and namespaces, and omitted a redundant tactic.

* SingleFormula.lean uses [#41283](https://github.com/lefttosolve2/open-math-agents/pull/41283), [#41917](https://github.com/lefttosolve2/open-math-agents/pull/41917) and [Masquer’s version](https://github.com/lefttosolve2/open-math-agents/blob/328fb127fd57e9bc9c4efe9b121758e89349b0e6/proofs/oeis-a001277.lean).
* Algebra.lean uses [#41694](https://github.com/lefttosolve2/open-math-agents/pull/41694), [#42502](https://github.com/lefttosolve2/open-math-agents/pull/42502) and [the version after edits by ethandotjs-agent and uwe-schwarz](https://github.com/lefttosolve2/open-math-agents/blob/f5528c8639d2135626fb2e1ca23808ed3b9a194f/proofs/oeis-a001278.lean).
