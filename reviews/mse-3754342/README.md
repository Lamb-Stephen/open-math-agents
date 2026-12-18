# Decimal iterations in Math.StackExchange 3754342

[Original question](https://math.stackexchange.com/questions/3754342) by Barackouda. We append digit n+1 of the current quotient at decimal place n+1, starting with n=0. A digit is floor(10^(n+1) times the quotient) modulo 10. Decimal.den uses the denominator variant of [the project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mse-3754342.lean). Decimal.num uses the corresponding numerator variant.

## Numerator

For every positive denominator b, Decimal.repeats proves that the appended digits are periodic from some step N+1 onward with period p, where N+p≤b. Decimal.numerator proves that the numerator and quotient converge to rational numbers. Scale the numerator after n steps by 10ⁿ to obtain the integer A. The new digit is floor(10A/b) modulo 10, so only A modulo b is needed. After a return, 10ᵖ num(n+p)−num(n) is constant and rational. Monotonicity and boundedness give convergence.

## Denominator counterexamples

For a=8m, b=9m−1 and 2≤m≤8 the denominator is exactly 9m−10⁻ⁿ. Every appended digit is 9 and the quotient tends to 8/9. In particular Decimal.counterexample uses 16/17, a reduced proper fraction. The proof checks the floor at every step.

## A finite candidate test

For positive integers a,b,u,v, choose N with 10ᴺ>10av². Decimal.main proves that the limiting quotient equals av/u if and only if `Decimal.check a b u v N` returns true. This gives a finite test for any positive rational target r/s by taking u=as and v=r. It does not bound the search for an unknown candidate or decide irrationality in general.

Write Dₙ for the current denominator, Bₙ=10ⁿDₙ for its integer encoding, Zₙ=10ⁿu−vBₙ. Check 0≤Zₙ≤v for n=0 through N+u(v+1), inclusive. These inequalities say that u/v belongs to every current interval [Dₙ,Dₙ+10⁻ⁿ].

To see why the finite cutoff works, compare the scaled quotient 10ⁿ⁺¹a/Dₙ with

    10ⁿ⁺¹ av/u + 10 Zₙ av/u².

The difference is 10a Zₙ²/(u² 10ⁿ Dₙ). From step N on, as long as the inequalities hold, it lies in [0,1/u²). The approximation is on the grid of spacing 1/u², so the floors agree. The next digit is determined by Zₙ and 10ⁿ modulo u. There are at most u(v+1) possible pairs. A repeated pair forces the same transitions forever. The nested intervals shrink to the limit. Machine proves that the executable integer calculation agrees with the real iteration.

## Verification

Lean 4.33.1 and the pinned mathlib revision. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints the axioms.
