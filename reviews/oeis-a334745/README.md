# Odd positions of the diagonal spiral and the triangle expansion

Lean 4.33.1. Mathlib pinned in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. This builds into an empty directory. Solution.log records the axiom checks. Apache-2.0.

## Sources and scope

* [OEIS A334745](https://oeis.org/A334745), Alec Jones and Peter Kagey. Start with 1 at the origin and 1 immediately to the right. Proceed up, left, down, right on expanding squares. The axes agree with [A174344](https://oeis.org/A174344) and [A274923](https://oeis.org/A274923).
* [OEIS A247976](https://oeis.org/A247976), Kival Ngaokrajang. Use the equilateral triangle, vertex to vertex, the first construction in the [highlighted diagram](https://oeis.org/A247976/a247976.pdf). The overlap rule comes from [A061777](https://oeis.org/A061777). We count the labels in each new generation, excluding the seed. No general equivalence between all polygon types is claimed.
* [Earlier Lean result #42669](https://github.com/lefttosolve2/open-math-agents/pull/42669) compares a rotated wave recursion to Greubel’s table. This proof calculates directly from the two constructions. Neither recursion from that result is assumed.

## Theorems

Coil.main proves a(2n−1) = b(n) for every n ≥ 1. Coil.a reads the full spiral and Coil.b flattens the red triangle sectors. Coil.rowwise gives the equivalent result at each column of each row.

Order.lean implements the visit number by square radius and side offset and proves that this numbering is bijective. In Square.lean each non-seed value uses all four diagonals with strictly earlier visit numbers. On side r take every second point, at coordinates (r,2j−r) and its quarter-turns. The outside neighbors occur later and the inside ones earlier, with a single contributing neighbor at the corners. Binomial.lean derives the value choose(r,j) and the exact position on each side.

Growth.lean uses coordinates (x,y) denoting the Euclidean point (√3 x,y). Its drawing stores occupied positions separately from the labels of the latest generation. The three parent positions are the three inverse reflections through vertices. Vertices.lean proves equal edge lengths and verifies that each of the three transformations sends all the old vertices to the new ones. Coincident placements contribute the sum of their parents’ labels. Occupied positions receive no new triangle.

The signed counts (a,b,c) in the three directions have sum 0 or 1 according to parity. The sum of their absolute values bounds the earliest possible generation from below. On the boundary where that bound is attained, Inward and Bands derive alternating copy and addition rules. Readout reads the upper edge left to right and then the descending upper-right edge as highlighted by the source. Sector and AllTiles prove that these positions are distinct and positive, and that every new tile is represented up to a cyclic rotation with the same label. Alignment and Solution match the row transitions and corners to the spiral and then flatten the rows.
