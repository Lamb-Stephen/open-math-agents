# Weighted Simsun sum, MathOverflow 224351

[Question and motivation](https://mathoverflow.net/questions/224351). The recurrence is taken directly from the question with a harmless empty row c(0,0)=1, c(0,k)=0 for k>0. This sets A(0)=1 and does not affect later rows.

Triangle bounds the recurrence by induction. The upper bound uses n(k+1)^n ≤ (k+2)^(n+1). The lower bound takes a single path in the recurrence from (2k,0) to (3k,k), then keeps k fixed.
Weight uses the actual factorial quotient in the definition of A and proves it equals the product of the first p−k positive odd numbers. This weight lies between (m/e)^m and (2p)^m for m=p−k.
High and Low prove matching growth scales. Write S=p³/(log p)². For log p ≥ 4,

    (S/(2 exp(7)))^p ≤ A(p) ≤ (128 S)^p.

In particular log A(p)=3p log p−2p log log p+O(p). The constants in the exponential are not optimized. The lower bound uses k=floor(2p/log p), the upper uses t≤exp(t) at t=(k+1)log(p)/(2p).

Solution proves the series in the comments converges for real x exactly at x=0. The coefficient estimates, including the term test, are unconditional. No prior finite identity is assumed.

With the pinned dependencies run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. See Simsun.bounds and Simsun.convergence.
