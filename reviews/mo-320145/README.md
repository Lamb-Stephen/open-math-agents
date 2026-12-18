# Short intervals for integer polynomial values

[MathOverflow 320145](https://mathoverflow.net/questions/320145). Ilya Bogdanov gave the interpolation lower bound and asked about equality at powers of two. The discussion includes concrete constructions through degree 16.

## Formulas

For n ≥ 1 and m ≥ n+1 distinct integer inputs with 0 ≤ P(x) ≤ d and P in ℤ[X] of degree n, Narrow.countBound gives

    (m−1)(n−1)! ≤ 2^(n−1) d.

The proof uses a divided difference on n+1 nodes including the two endpoints. The first denominator spans at least m−1. Each remaining order-j difference has denominator at least j. The top divided difference is a nonzero integer.

For m=n+1, Narrow.exactWidth and Narrow.equality prove equality in n! ≤ 2^(n−1)d is possible exactly when n is a power of two. In this case d=n!/2^(n−1) and an extremal polynomial is

    Σ (−1)^(k−1) [d 2^(k−1) / k!] x(x−1)…(x−k+1),   k=1,…,n.

The coefficients in brackets are integers by the 2-adic valuation of factorials. The leading coefficient is a unit and the values at 0,…,n alternate between 0 and d by the binomial theorem.

## Finite formula for either input count

Narrow.both certifies Narrow.minimum for both m=n+1 and m=n+2. Narrow.main permits any m>n. This is a finite characterization, not an efficient evaluation algorithm or a closed formula for all degrees.

1. Test d from 0 to (m−1)^n. The last is feasible using x^n.
2. Translate the smallest input to 0. All inputs are in [0,2d]. Otherwise the endpoint values must agree by divisibility of differences, and every input lies more than d from at least one endpoint. All values would coincide, impossible.
3. Enumerate candidates of degree n bounded in absolute value by B=d on the chosen inputs. For degree zero take all integer constants in [−B,B]. Otherwise use c+(X−a)Q for a in [0,2d], c in [−B,B], with Q from the same enumeration at degree one less and bound 2B. This covers every possibility by taking a to be a chosen input, c=P(a), and dividing. On the remaining inputs the absolute value of the quotient is at most 2B.
4. Keep only polynomials of the required degree with at least m hits on [0,2d]. Take the first successful width.

The Lean search uses mathematical Finsets and noncomputable polynomial operations. The proof establishes the finite minimum without running the enumeration.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh` for the pinned versions.
