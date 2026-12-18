# Strict higher-order maximal independent sets in labeled cycles

Lean 4.33.1. Run from a directory containing all these files with their original names. Use `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. The script checks the sources in dependency order in a fresh build directory. Solution.lean prints axiom dependencies.

## Statements and sources

* [A007390](https://oeis.org/A007390) and [A007392](https://oeis.org/A007392). See [Yanco and Bagchi](https://oeis.org/A007380/a007380_1.pdf) for order k and [Yanco’s letter and email](https://oeis.org/A007380/a007380.pdf) for strictness and the empty-set convention.
* Graph.lean and Sets.lean define independent vertex subsets of the cycle on Fin n. A larger independent set must exist. For order −1 require nonemptiness. For order 3 every larger independent set must differ in more than three vertices. Labels are retained. The two entries have offset 1. Use zero before simple cycles begin at 3, including the constant coefficient.
* Improve.lean and Stable.lean characterize stability by domination and a selected vertex two steps from each selected vertex. An improvement removes at most one vertex. With one removal it must add both neighbors, forcing the two outer positions to be empty.
* Machine.lean through EnumCycle.lean count the cyclic binary strings by summing over four-bit initial windows. After four steps the initial state is forgotten, so each input has exactly one closing state. Scan.lean proves finite path identities by kernel reduction. Recurrences.lean propagates them to all lengths.
* Decode.lean and Translate.lean identify the forbidden patterns 11, 000 and 00100. Independently, the number of 00 edges is n minus twice the size. The budget-one machine counts sets attaining floor(n/2). Positivity proves attainment.
* Count.lean and Link.lean remove exactly the maximum sets and, for order −1, the empty set. They derive the two numerical descriptions used by Irvine. Solution.lean proves both of Barker’s conjectures and Mathar’s generating function and recurrence from n = 13, with failures at 10 and 12.

## Attribution

Lucas.lean and Third.lean adapt existing Apache-2.0 algebra and numerical definitions from [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/251fa4596bd69d285f1988959feb825264842ca9), including [#41715](https://github.com/lefttosolve2/open-math-agents/pull/41715) by Genbox and work by rgoldman73-dev, [#32005](https://github.com/lefttosolve2/open-math-agents/pull/32005) by rexmhall09 and work by ivillar. Imports, namespaces and project wrappers have been adapted. The graph-to-sequence proofs here supply the missing combinatorial identification.
