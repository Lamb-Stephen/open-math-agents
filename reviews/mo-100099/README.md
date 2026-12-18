# A bounded-career collaboration model without a limiting slope

[MO 100099](https://mathoverflow.net/questions/100099) asks about the evolution of the Erdős-number distribution and whether the average is linear. This is a deterministic model for a logical question about the assumptions. It is not fitted to publication data.

## Model

The root has date 0. One new author arrives each year t ≥ 1 and publishes one joint paper that year with an older author. The parent joined either one or two years earlier. Careers can therefore consist of the arrival year and the next two years. The graph at time T retains all earlier collaborations. The mean counts all T positive-date authors, excluding the root.

Group the years into pairs 2j+1, 2j+2. At the first year use lag one. At the second use lag one when b(j) is true and lag two otherwise. For every schedule b the distance from the root to author t at any time T ≥ t is

    floor((t+1)/2) + number of true bits b(j) for 0 ≤ j < floor(t/2).

Mentor.distance proves minimality for undirected paths, including paths using later vertices. Every edge changes the displayed value by one and the parent chain realizes this length.

## Consequences

* Mentor.evolution adds one to the new author's bin. Mentor.thin bounds each bin by two, and Mentor.finalCount gives cutoff 2k for distance k.
* Mentor.growth bounds the sum of distances between T(T+1)/4 and T(T+1)/2. Thus the mean grows on a linear scale.
* Mentor.schedule takes b(j) true when the base-16 integer logarithm of j is even, using log 0 = 0. At T = 32·16^r the average divided by T is at least 15/32 for even r and at most 5/16 for odd r. Mentor.main rules out convergence to any real constant.

Fixed entry rates, paper rates and career lengths alone therefore do not force an asymptotic slope.

## Verification

Use Lean 4.33.1 with the pinned mathlib revision. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints the axiom reports.
