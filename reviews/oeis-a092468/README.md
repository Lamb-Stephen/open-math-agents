# Kotesovec's ratio limit for A092468

[OEIS A092468](https://oeis.org/A092468) has two conflicting index conventions, as documented in [issue 178435](https://github.com/lefttosolve2/open-math-agents/issues/178435). Ratio.a follows the PARI program and the b-file, requiring i ≥ j ≥ k ≥ 0 and i+j+k=n. The summand in ℚ is (n+2k)!/(i! j! (3k)!). This gives a(2)=3. The title instead places k last in increasing order and gives 5 there. [The previous disproof](https://github.com/lefttosolve2/open-math-agents/pull/16823) concerns that convention.

Ratio.main proves the stated limit, including the exact nested radical. Ratio.index and Ratio.growth together give a(n)/Lⁿ → c for a positive c.

## Argument

1. Remove the order constraints. Summing over j at fixed s=i+j gives binom(3n−2s,s)2ˢ. The sum over s is v(3n), where v(m) counts words of total cost m with one letter of cost 1 and two letters of cost 3. Words proves v(m+3)=v(m+2)+2v(m) by Pascal's identity.
2. Let l be the positive root in [1.6956,1.7] of l³=l²+2. Cubic proves l³ equals Kotesovec's L. Stable and Whole show that u(m)=v(m)/lᵐ has geometrically decaying successive differences. The quantity u(m+2)+(1−1/l)(u(m+1)+u(m)) is a positive constant, so u converges to a positive limit.
3. With ρ=0.20515, y=0.1987, z=0.59615 we have ρ+y+z=1, y<ρ, yz³>ρ² and ρL>1. If j≤k, multiplying a summand by ρⁿ gives at most that multinomial coefficient times ρⁱ yʲ z³ᵏ, hence at most 1. Tilt proves this with two binomial expansions. Even (n+1)² such terms are negligible compared with Lⁿ.
4. Pair the terms for (i,j) and (j,i). Each pair contributes one copy to the ordered sum except for exclusions and ties. A retained tie i=j has j≥n/3. Ties proves (j+1) binom(2j,j)² ≤ 16ʲ by induction, so the relative contribution of ties goes to zero.
5. Bounds and Growth squeeze twice the ordered sum between the unrestricted sum minus the tail bound and the unrestricted sum plus the tie bound. Index proves the reindexing bijection and the exact factorial identity. Solution takes the ratio.

## Verification

Lean 4.33.1, mathlib pinned in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints the axiom dependencies.
