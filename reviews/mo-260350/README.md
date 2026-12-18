# Small multipliers modulo a prime

[Original question](https://mathoverflow.net/questions/260350). The comments anticipate that no constant multiple of p/k suffices. Here is an elementary construction plus a square-root sufficient threshold in the half-range case, improving the order of the earlier powers-of-two threshold there.

**Upper bound.** Ratios.upper proves that for a prime p>2, k≥floor(p/2), and a nonzero residue set S of size s>3√p+4, some distinct x,y in S satisfy y=jx with 1≤j≤k. For a residue t use the score cos(4πt/p)−2sin(2πt/p). It is at least one on the upper half and at least −3 everywhere. In the absence of a pair the sum of scores of y/x is at least s(s−4). Character orthogonality and Cauchy–Schwarz bound the bilinear sums at each of the two frequencies by s√p, so the score sum is at most 3s√p.

**Construction.** Ratios.large works for every integer b≥2. For t desired points take b^i−1 with t<i≤2t. Take p arbitrarily large congruent to one modulo their product, using mathlib's theorem on primes congruent to one. For different points x,y, the remainder r of y modulo x satisfies 0<br<x by exponent subtraction. If mx=qp+y with bm≤(b−1)p, then bq≤(b−1)x. But q+r is divisible by x, while 0<q+r<x. Thus no such pair occurs. Ratios.noConstant formalizes the consequence for k=floor(p/2).

These results do not identify the optimal threshold. The upper estimate concerns every prime above two, the construction an unbounded set of primes for each fixed size and b.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh` for the pinned versions.
