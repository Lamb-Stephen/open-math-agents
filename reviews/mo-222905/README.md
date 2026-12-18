# Geometric shortest path gaps

[MathOverflow 222905](https://mathoverflow.net/questions/222905) specifies positive geometric weights with mean 1/p_e. Independence is unspecified. We work conditionally on a fixed finite topology, with an arbitrary nonempty finite family P of edge sets. Use the simple paths between the two vertices. Positive costs make repeated edges unnecessary. This representation requires neither a distribution on topologies nor a restriction to a particular graph class.

Geo assumes measurable positive integer costs and P(X_e>k)=(1-p_e)^k. The means, integrability, and expected excess over a threshold t, (1-p_e)^t/p_e, are proved. We use the same minimum-of-integrable-functions induction as OMA #73347, Apache 2.0.

Routes.detour: Choose any reference route R. Let A contain every edge in R which any competing route can omit. Pick natural thresholds t_e with
    sum_{e in R minus Q} t_e ≤ |Q minus R|
for every Q. Then 0 ≤ d₂−d₁ ≤ sum_{e in A} (1−p_e)^t_e / p_e. Indeed the time saved by Q is at most the cost of the skipped edges less one per added edge. This is at most the sum of the positive excesses over the thresholds. Take expectations and use the least mean cost ≤ the mean cost of R. Common edges can be omitted from A. Routes.main specializes to L added edges per skipped edge. This bound requires no independence.

Routes.cert and Routes.sharp: one direct geometric edge competing with a bypass of t deterministic unit edges attains the bound (1−p)^t/p for 1/p≤t. Routes.vanishing proves decay at fixed p. Routes.large uses even t=2m and p=1/t, producing an explicit probability measure and a gap ≥ t/4 even though these graphs have just one cycle.

Routes.ambiguity: a four-edge diamond with two two-edge routes, every marginal geometric with p=1/2, can have d₂−d₁=0 or 2 on the same probability space. In one coupling all four delays agree. In another, a fair choice makes one arm cost exactly two, while each edge on the other arm takes one plus a fresh positive geometric delay. These examples illustrate dependence and make no independence claim.

Lean 4.33.1. In a clean directory run lake update, lake exe cache get and lake env bash verify.sh.
