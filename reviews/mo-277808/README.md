# Sharp local degree bound in chordal graphs

[MathOverflow 277808](https://mathoverflow.net/questions/277808). The definitions Chordal and goodCount are from [Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-277808.lean) by @marcusbuffett (Apache-2.0), with namespace changed. We use the perfect elimination ordering characterization of finite chordal graphs and the actual induced neighborhood clique number from mathlib.

Special.main classifies all natural multipliers k. A positive fraction exists exactly for k ≥ 3. Special.sharp gives the optimal fraction (k−2)/(k−1) for every k ≥ 2, using k = a+2 in the Lean statement.

Orient edges from earlier to later. Each vertex sends 1/ω(N(v)) to each later neighbor v. The sender and all later neighbors form a clique. Hence each recipient's neighborhood clique number is at least the sender's outdegree. Each sender spends at most one. A vertex v with degree greater than k ω(N(v)) receives more than k−1, since its own outdegree is at most ω(N(v)). This bounds the exceptional fraction by 1/(k−1).

For sharpness take r² vertices on a line, adjacent at distances from 1 to r. Split them into r consecutive blocks of size r. For each block attach (k−2)r+1 new independent vertices, each joined to exactly that block. Eliminate all the new vertices first and then sweep the line from left to right. Every neighborhood has clique number at most r. Except for at most 2r endpoints, the original vertices have degree kr+1. The resulting upper bound on the proportion tends to (k−2)/(k−1). Lean uses an explicit Archimedean choice of r.

The order argument is in Cliques, OrderGraph, Mass and Fraction. The construction is in Strip, Degree and Examples. Solution combines them.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh`.
