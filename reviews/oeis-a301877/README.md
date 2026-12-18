# A301877 from consecutive blocks of positive integers

[OEIS A301877](https://oeis.org/A301877) gives two conjectures by Colin Barker. The earlier [statement](https://github.com/lefttosolve2/open-math-agents/pull/22912) and [disproof](https://github.com/lefttosolve2/open-math-agents/pull/23077) already exposed their incompatibility at index 11. The short disproof on main credits @rexmhall09 and @LordMike. The goal here is to settle the two claims individually, including a general replacement for the false one.

## Interpretation

The first four groups are singletons and the next two have lengths 2 and 3. With the offset-zero convention N(0)=N(1)=N(2)=1 for [A000930](https://oeis.org/A000930), this means size(1)=1 and size(n+2)=N(n), as in the earlier formalization. This agrees with the listed groups, term data and stated formula. Reading the prose N(n) with no offset adjustment would give a different sequence. Index 0 is an empty block so the series starts at degree one.

## Proof

* Groups defines actual consecutive blocks using the total sizes of all preceding groups. It proves the starting point and the doubled arithmetic sum formula.
* Law expands the Narayana recurrence into three consecutive values and proves the correct order-nine relation by a polynomial identity. Barker matches the initial coefficients and all later ones, proving the proposed generating function in ℤ[[X]].
* Residual defines the error as actual minus predicted for the printed order-seven recurrence. For k = n+19, twice this error is minus a polynomial in N(n)−1, N(n+1)−1 and N(n+2)−1 with positive coefficients and constant term 8164. Thus the prediction strictly exceeds the answer there. Failure checks indices 11 through 18 separately.
* Solution proves the generating function, the corrected recurrence and failure of the printed recurrence at **every** index in its proposed range.

Use Lean 4.33.1 and the pinned mathlib revision. Run `lake update`, `lake exe cache get` and `lake env bash verify.sh`. Solution.lean prints dependencies.
