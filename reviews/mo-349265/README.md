# Iterated removal of singleton Pythagorean triples

[Original MathOverflow question](https://mathoverflow.net/questions/349265). The product-square idea comes from the question. See also [PR 87165](https://github.com/lefttosolve2/open-math-agents/pull/87165) for an example. The Lean proof here treats the infinite process and both questions.

We count a triple once, with its two positive legs in increasing order, allowing common factors. Live d t means t remains after d simultaneous removal rounds. Stable means Live d for every natural d. Link means membership in a common stable triple.

**Cycles.** Every surviving integer reaches a product square in at most two links, one if it is at least 12. The destination belongs to a four-cycle with four different integers and four different stable triples. Each of the six rows and columns of the product square is stable. Distinct ratios of the first two entries ensure no row equals a column.

**Key step.** For x ≥ 12 use the canonical triple beginning with x. Its second entry y is (x²−1)/2 for x odd or x²/4−1 for x even. Its third entry is y+1 or y+2 respectively. The second entry is a product f g:

* Odd x gives f=(x−1)/2 and g=2f+2.
* Even x gives f=x/2−1 and g=f+2.

In both cases f,g ≥ 5 and their own canonical triples have different leg ratios. Their product square permanently supports y. If a distinct triple containing x survives d rounds, so does the canonical triple. This is induction on d. The distinct triple supports x, the square supports y and the canonical triple beginning at the hypotenuse supplies the last support using the previous induction level. Thus no assumption about survival of an infinite chain is needed.

**Decision procedure.** For a query x set K=max(12,x). Enumerate all triples whose smallest entry a is at most K. For each a and u up to K use u=c−b and v=a²/u=c+b, reconstruct b and c and check validity. Filter repeatedly, requiring another triple for each entry at most K only. Stop when unchanged. Every true survivor stays in this pool. Conversely every triple left at termination survives every global round by induction. For entries above K the canonical triple is distinct since that entry is not the minimum, so the key step supplies it. This also proves that each stable integer belongs to two distinct stable triples. The only triples wholly below 12 are disjoint, so at least one of those two reaches 12 or higher.

Run `lake update`, `lake exe cache get`, and `lake env bash verify.sh` with the pinned versions. CoreTriples.main combines the two conclusions. CoreTriples.allCorrect proves the batch version of the algorithm. To run it, append the following to Solution.lean in a working copy before running the build:

```lean
#eval CoreTriples.decideStable 9
#eval CoreTriples.survivors 64
```

The module dependencies for these examples are the same as for the proof. The examples are unnecessary for verification.
