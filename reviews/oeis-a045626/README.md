# A045626 from mutually tangent spheres

[OEIS A045626](https://oeis.org/A045626) cites H. S. M. Coxeter's *5 spheres in mutual contact*. Ralf Stephan proposed the generating function in 2004. The [earlier Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/19043) and proofs [19327](https://github.com/lefttosolve2/open-math-agents/pull/19327) and [39019](https://github.com/lefttosolve2/open-math-agents/pull/39019) use the program recurrence. Solution.lean uses that definition and short rational coefficient calculation with credit. The geometric derivation and the identity directly for the real bends are separate.

## Precise scope

Bend.main proves existence and a universal statement. Sphere uses Cartesian coordinates in Euclidean three-space with nonzero signed radius. Bend is the reciprocal of that radius. Touch means squared center distance equals the square of the sum of signed radii. Each window of five spheres has all ten contacts. The initial bends are −1, 2, 3, 3, 5. Advance means that the new sphere is different from the sphere leaving the window. This expresses the loxodromic continuation. Repeating five spheres cyclically would otherwise qualify.

Packing proves the negative sphere has radius −1, each subsequent radius is positive and at most one half, every sphere lies inside the unit enclosure and all inner spheres have disjoint open interiors. This also excludes coincident opposite orientations. The recurrence, integrality and generating function are conclusions.

## Argument

* Sphere lifts a sphere of center p and signed radius r to (1,p,|p|²−r²)/r. The bilinear pairing B has self-value 2 and value −2 exactly at contact.
* Bend shows that five pairings with a frame determine a vector, by explicitly inverting their Gram matrix. Reflect finds the second possible sphere. Subtract the outgoing vector from the sum of the other four. Any solution lies on the line joining these two vectors, and its self-pairing leaves only the two endpoints. This handles equal bends without assuming that different spheres have different bends.
* Chain projects to the first coordinate. Seed and Realize construct an infinite chain using √3 and show every radius is defined. Packing studies each fixed earlier sphere's pairing with the whole tail.
* Series proves Stephan's formula by comparing coefficients directly for the real bends. Solution also gives the program comparison and rational version.

## Verification

Use Lean 4.33.1 and the pinned mathlib revision in lakefile.toml. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh`. Solution.lean prints axiom dependencies.
