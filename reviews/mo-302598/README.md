# Counting invariant orbit sums and triangles

[Question](https://mathoverflow.net/questions/302598) · [OEIS A030533](https://oeis.org/A030533) · [Left to Solve review](https://github.com/lefttosolve2/open-math-agents/issues/122052).

The link proved here is a dimension identity and, in degree six, an explicit labeled bijection. It gives neither a construction of all strongly regular graphs nor an existence result for the Conway graph.

## Model

Use the real signed permutation realization of the plus type extraspecial group in dimension four, acting on complex polynomials. Index the coordinates by the two-bit strings 00,01,10,11 in that order. The generators used here are the double transpositions (01)(23), (02)(13) in zero-based coordinate indices, and the diagonal sign changes on coordinates {0,1} and {0,2}. These are translations and signs of affine linear functions on the two-bit space. Translating a sign change to its complement generates −I. Thus there are eight even sign patterns and four translations, giving the usual 32 signed permutations. The group identification is background. The Lean statement uses these generators directly.

An exponent tuple x indexes the coefficient f(x). Homogeneity of degree 2n requires vanishing off total 2n. Changing the signs of two variables multiplies a coefficient by (−1) to the sum of their two exponents. Invariant in Coefficients.lean imposes these conditions and the two double transpositions. No Molien coefficient formula is assumed.

## Counting

For odd n, after imposing the signs all exponents have the same parity. Removing that common parity and halving leaves a weak composition of n or n−2. Exactly one coordinate has an exceptional parity in this new tuple. Translating it to the first position selects one representative per orbit of four. The map expand gives a linear parametrization by one complex weight per representative. The dimension is (n+1)((n+1)²+2)/12.

Graphs.lean uses symmetric loopless 0/1 adjacency with constant degree k, one common neighbor on edges, and two off edges for distinct vertices. It counts ordered triangles divided by six. Molien.main proves the equality with the invariant dimension for n=k−1 and k≥2. The count follows from 2v=k²+2 and 6T=vk.

## The six polynomials

Molien.sixth gives exactly the six orbit sums in the question, each scaled by 1/4. With row and column numbers starting at zero, the listed order is row 0, column 1, row 1, row 2, column 2, column 0. The three exponent patterns of type (4,2,0,0) distinguish the three nonzero two-bit differences and go to columns. The other three patterns go to rows in their listed order. Molien.association verifies the bijection, and Molien.decomposition proves the expansion of every degree-six invariant.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh`.
