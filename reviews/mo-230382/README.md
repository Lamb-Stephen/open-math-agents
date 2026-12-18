# Exact maximum of a product of binomial coefficients

[Original question](https://mathoverflow.net/questions/230382). The comments already point out the complementary obstruction. This answers the optimization question for every N ≥ 2. As in Left to Solve mo-230382, j ranges from 0 to r. Out-of-range binomials contribute zero.

For N ≥ 3 the maximum is
* C(N−1,r) below the midpoint (take m₀=1 and j=0)
* C(N−1,r−1) above it (take m₀=1 and j=1)
* 2 C(N−2,r−1) at equality (take m₀=2 and j=1).

For N=2 the maximum is 1. N=1 has no admissible split.

Central.lean proves the successive ratios of B(i)=C(2i,i) increase by cross multiplication. Thus B(a+1)B(b+1) ≤ 2 B(a+b+1). Off.lean uses this for odd total 2r+1. Bounding both factors by their middle coefficients suffices since the odd factor contributes half the next central binomial. This provides the boundary for Pascal induction below half. AllCases.lean uses complementation above half. At equality split one factor by Pascal and use the odd bound twice. Solution.lean supplies the witnesses and proves IsGreatest.

Use the supplied Lean and mathlib versions. Run `lake update`, `lake exe cache get` and `lake env bash verify.sh`. The final file prints axiom dependencies for Split.main and Split.two.
