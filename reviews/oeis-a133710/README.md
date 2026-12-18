# Three labeled sets covering unlabeled elements

[OEIS A133710](https://oeis.org/A133710) is column 3 of [A133709](https://oeis.org/A133709). The parent entry cites Burger and van Vuuren, Balanced minimal covers of a finite set, Discrete Math. 307 (2007), 2853–2860, and gives Mathar’s Maple formula. Here we derive the three-label count directly.

Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh` in a directory with these files. The toolchain is Lean 4.33.1 and the mathlib revision is fixed in lakefile.toml. Solution.lean prints the axiom dependencies.

* Covers.lean defines a cover by its incidence multiset. An element records the set of labels containing it. A multiset of size m forgets the order of the m elements and retains repeated incidence patterns. Sym is equivalent to vectors up to permutation by Mathlib's Sym.symEquivSym'. IsCover requires every pattern to be nonempty, every label to occur and each pair of different labels to be distinguished by some element.
* Patterns.lean permits a additional free labels alongside the r constrained ones. In all cases every element must be covered. With no constrained labels, Empty.lean gives the multiset count from 2^a − 1 patterns.
* Classify.lean, Duplicate.lean and SplitCover.lean show that making one free label constrained excludes exactly r + 1 disjoint classes. The new label is empty or copies one of r distinct nonempty sets. Removing the new label in these cases leaves all elements covered, and the proof gives inverse maps.
* Column.lean applies this rule to three labels to give binomial(m+6,m) − 6 binomial(m+2,m) + 11 for positive m. Solution.lean identifies the output with the Maple count, proves the zero coefficient separately and derives Barker’s two conjectures.
* Algebra.lean reuses the Apache-2.0 statement and algebra from [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/251fa4596bd69d285f1988959feb825264842ca9), including [#23819](https://github.com/lefttosolve2/open-math-agents/pull/23819), [#24605](https://github.com/lefttosolve2/open-math-agents/pull/24605) by agchua and subsequent revisions. The imports, namespace and theorem header are adapted.
