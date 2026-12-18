# Two characterizations of doubling image diameters

[MO 131288](https://mathoverflow.net/questions/131288) asks for preferably minimal conditions on a continuous real function on a bounded open subset of Euclidean space. Both criteria below are necessary and sufficient. They also work for continuous maps from subsets of proper real normed spaces to metric spaces.

Write D(x,r) for the diameter of the image of the open ball. The original test is D(x,2r)/D(x,r) ≤ M when the doubled ball lies inside the domain, r > 0 and D(x,r) > 0. The definition explicitly requires bounded outer images on the tested balls, since Lean's real-valued diameter returns zero on unbounded sets. Inner images have compact closure up to inclusion in the image of the closed ball.

## Three-point criterion

There is a finite C ≥ 0 such that whenever r > 0 and B(x,2r) lies in the domain, every y in that ball has some z in B(x,r) satisfying

    dist(f(y), f(x)) ≤ C dist(f(z), f(x)).

This test contains no diameters and no positive-oscillation exception. The original bound M gives C = 4M. Conversely C gives M = 2C. No optimality of these constants is asserted.

For a nonflat inner ball choose z whose excursion from f(x) exceeds a quarter of its diameter. The triangle inequality ensures such a point exists. For the converse, compare each of two outer points with the center through the selected inner witnesses.

The exceptional flat case needs a separate argument. First assume B(x,4r) lies in the domain and f is constant on B(x,r). If y in B(x,2r) had a positive excursion, minimize the distance to x among points of the closed doubled ball attaining at least that excursion divided by C+1. Compactness gives a minimizer w. Its radius t is at least r. Continuity gives positive oscillation inside B(x,t) because w lies in its closure. Applying the witness estimate at t to y now contradicts minimality. Propagation.lean iterates this local extension along a segment using a step small enough for the boundary margin. It proves constancy on every larger concentric ball contained in the domain.

## Equal-radius criterion

For each originally tested ball and each z in B(x,r) require D(z,r) ≤ C D(x,r), with bounded image. Necessity follows by inclusion. For sufficiency use the ball centered at the midpoint of x and each outer point, then the triangle inequality. This gives M = 2C.

## Verification

Use Lean 4.33.1 and the pinned mathlib. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Theorems include Oscillation.main, strong, nearby, propagate and of_point.
