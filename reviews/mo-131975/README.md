# Smooth nonpolynomial with every equidistant top divided difference zero

[Original MathOverflow question 131975](https://mathoverflow.net/questions/131975). The asker clarified in the comments that f should at least be continuous. The question specifically suggests adding infinite differentiability or analyticity. This proof gives a negative answer even for infinite differentiability. It does not settle the real-analytic variant.

## Result

Smooth.main constructs a single f : ℝ → ℝ of class C^∞ with

    [0, 1/n, 2/n, ..., 1 ; f] = 0   for every integer n ≥ 1.

No real polynomial agrees with f on [0,1]. Smooth.counterexample specializes this to the exact node indexing N+m and includes continuity on [0,1] for every N. The recursive dividedDifference definition in Knots is taken from OMA mo-131975 (Apache 2.0). The result addresses the continuity gap raised in #111318 about #72857.

## Construction

Let L_n(f) = ∑_{j=0}^n (−1)^(n−j) choose(n,j) f(j/n). Its vanishing suffices by the forward-difference identity. Choose A=6^36 and a sufficiently large cutoff R. For every n≥R select k_n coprime to n in

    n/4 − 100 A √n ≤ k_n ≤ n/4 − 90 A √n.

The elementary sieve counts integers ≤x avoiding the primes in S with error ≤3^|S| from a linear function of slope ≥2^(−|S|). This follows recursively by removing multiples of a prime p using the count up to floor(x/p). For the prime divisors of n, 6^|S| ≤ A√n by bounding 36 by each prime ≥36 and accounting for smaller primes separately. Thus the displayed interval is long enough.

Fix a smooth bump B supported in [−1,1], with B(0)=1 and values in [0,1]. Start with B(64Rx−2). Its support misses all grids of orders 1 through R−1. At order n≥R, with current function g, add

    a_n B(4 n² x − 4 n k_n),
    a_n = −L_n(g) / ((−1)^(n−k_n) choose(n,k_n)).

Coprimality and the radius 1/(4n²) imply this bump can hit a grid of order m<2n only at m=n, j=k_n. Thus it cancels exactly the required equation and preserves every earlier one.

On any grid of order m≥2n which the bump hits, j/m ≤ (k_n+1)/n. The placement inequalities imply j+floor(√m) ≤ k_m. The seed also obeys this last restriction. Therefore immediately before correcting order m, every nonzero sample lies at least floor(√m) indices to the left of k_m. Binomial coefficients at least double per step up to k_m≤m/4. Hence when |g|≤2 we have

    |a_m| ≤ 2(m+1) / 2^floor(√m).

Take R so large that this is ≤1/(m+1)−1/(m+2) thereafter. The sum telescopes, closing the bound |g|≤2 by induction. Each derivative of order r of an unweighted bump is bounded by C_r m^(2r), so the series of every fixed order has a summable uniform bound. Lean uses contDiff_tsum_of_eventually to conclude smoothness.

All corrections vanish outside (1/16,1/2). At x=1/(32R) the seed is one and all corrections are zero. The function is identically zero on [1/2,1]. This proves nonpolynomiality by infinitely many roots. No numerical approximation or finite grid cutoff is used as evidence for the infinite claim.

## Verification

Run lake update, lake exe cache get, then lake env bash verify.sh in a clean directory containing the pinned files. Lean 4.33.1. The script compiles all 18 modules with a fresh output directory. See Solution.lean for the final statements and axiom checks.
