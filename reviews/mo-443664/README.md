# Fractional extreme points in all binary ranks at least three

[David Roberson's MathOverflow 443664](https://mathoverflow.net/questions/443664) asks about extreme points and specifically mentions the three-dimensional binary group. Related work includes [Árnadóttir and Roberson](https://arxiv.org/abs/2501.00196) on group-invariant correlations. OMA #29218 characterizes feasibility by positive semidefiniteness and identifies the permutation solutions. Here we give a family of fractional vertices.

In the order 000,001,...,111 take one third of

    3 0 0 0 0 0 0 0
    0 0 3 0 0 0 0 0
    0 1 0 1 0 0 0 1
    0 1 0 1 0 1 0 0
    0 0 0 1 1 0 1 0
    0 1 0 0 1 0 1 0
    0 0 0 0 0 1 1 1
    0 0 0 0 1 1 0 1

Cube.vertex proves membership and extremality (arbitrary strict convex combinations) in the original two-sided doubly stochastic intersection. Real entries suffice because nonnegative numbers are real and the characters here are signs. The transform uses H(a,i)=(-1)^(a·i) and division by 8 for the pair of normalizing factors. Chars checks multiplicativity and orthogonality. Cube.transform gives the exact conjugate D/3.

Every zero in either table is inherited by both endpoints of a convex decomposition. On the 20 entries left in the first table, all row sums, columns 1,3,4,5,6 and the transform zeros (1,1),(1,2),(1,4),(2,3),(3,6),(5,7),(7,3) determine everything. Certificate checks an integer left inverse up to the factor 24 using kernel reduction. Recover turns that certificate into an identity over arbitrary real entries. The search used linear programming and exact rational linear algebra. Neither is trusted by the proof.

Cube.main tensors the vertex with the identity on d additional binary coordinates for every natural d. The two tables are block diagonal in those coordinates. For each zero of D, a column of Walsh coefficients of the corresponding slice values vanishes. Orthogonality then forces those values to vanish in every diagonal slice separately, where the original rigidity applies. Cube.formula verifies that the iterated transform is exactly the ordinary product character formula, including the normalization. Cube.binary_char and Cube.binary check binary characters and orthogonality. This provides examples, leaving exhaustive classification open.

Run lake update, lake exe cache get, then lake env bash verify.sh in a clean directory. Lean 4.33.1.
