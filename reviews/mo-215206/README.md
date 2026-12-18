# Explicit upper bounds for integer Lipschitz functions on a rectangle

[MathOverflow 215206](https://mathoverflow.net/questions/215206) asks for an upper bound with the value at (0,0) fixed. The cited sequences such as [OEIS A068748](https://oeis.org/A068748) use horizontal and vertical adjacency, which corresponds to Manhattan distance. The norm in the question could also mean Euclidean distance. Lattice.main covers both, with the all-pairs conditions on the full grid {0,...,m} × {0,...,n}. The Euclidean condition is squared in the definition. The cardinalities are of finite sets of integer-valued functions for any fixed integer corner value.

Use b^(mn) min(c^m 3^n,c^n 3^m).
* Euclidean distance admits b=219/100, c=319/100.
* Manhattan distance admits b=463/200, c=769/250.

Give a column of heights a weight equal to the product over its successive differences of w(0)=c−2 and w(±1)=1. On one strip, write a for an old vertical difference and x,y for the lower and upper horizontal displacements (−1,0,1). The transition entry from x to y is w(a+y−x), extended by zero outside the three allowed increments. With Euclidean distance also discard transitions unless |a+y|≤1 and |x−a|≤1, necessary by integrality on diagonals.

QEdge and QDiagonal check the six three-by-three bounds ‖T_a u‖² ≤ b² w(a)² ‖u‖² by exact rational quadratic inequalities. Transfer applies them down a column starting and ending with the all-ones vector. Hence the total weight of extensions of a fixed column is at most 3 b^m times its weight. Offsets determine the extension uniquely. The initial weighted sum is c^m since the corner is fixed. Iterate, use weights ≥1 and transpose for the minimum. The Euclidean proof only uses necessary local conditions, sufficient for this upper bound.

This addresses the two-dimensional question behind #79709 and #122190. No optimality claim. Lean 4.33.1. Run lake update, lake exe cache get and lake env bash verify.sh in a fresh directory.
