# Exact uniform threshold for a damped iterated inequality

[Original problem](https://mathoverflow.net/questions/299520). Write Kp(t) for the integral from 0 to t of exp(−κ(t−s)) p(s) ds. The nonlinear term is I(p)=K(p Kp). This is exactly the nested term in the question by associativity.

Damping.main proves that for fixed κ,C > 0 and A ≥ 0 there is a common finite upper bound for all p on all finite intervals, for all continuous nonnegative forcing a ≤ A, exactly when 4CA ≤ κ².

* Damping.barrier gives a finite-horizon test using J(T)=(1−exp(−κT))/κ. If A+C(J(T)B)² < B then p stays strictly below B.
* Damping.uniform allows A+C(B/κ)² ≤ B. It also gives p(t) ≤ a(t)+C(J(t)B)². For A > 0 in the bounded regime one may use B=2A (Damping.critical).
* Damping.unbounded uses a constant forcing A. Once 4CA > κ² choose L with 4CA J(L)² > 1. Completing a square gives d>0 such that B+2Ld ≤ A+C(J(L)B)² for every real B. Set p(t)=A+d max(0,t−2L). After time 2L restrict each integral to its last L units, giving I(p)(t) ≥ (J(L)p(t−2L))². The resulting p tends to infinity.

The unbounded example concerns growth across time horizons. It makes no assertion of finite-time blowup.

Kernel.lean and Barrier.lean adapt the continuity and first-crossing arguments by @marcusbuffett in [PR 59473](https://github.com/lefttosolve2/open-math-agents/pull/59473), Apache-2.0. The window estimates retain damping, and a second pair of estimates in the reverse direction proves necessity.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh` with the pinned versions.
