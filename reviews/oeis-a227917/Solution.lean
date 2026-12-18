import Enumerate
import Weights
import Laplace

namespace Plane

/-- Labels are 1 through n. Empty branches are not vertices. -/
noncomputable def a (n : ℕ) := (family (Finset.Icc 1 n)).ncard

theorem formula (n : ℕ) : a n = trees n := by
  rw [a,(size _).2,show (Finset.Icc 1 n).card = n by simp]
  unfold count trees
  rw [stirling]
  simp only [term,Nat.one_ascFactorial]

theorem main (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = 2^(n+1) * ∫ x in Set.Ioi (0:ℝ), (∏ j ∈ Finset.range n, (x+(j:ℝ))) /
      Real.exp (2*x) := by
  rw [formula]
  exact laplace n hn

end Plane

#print axioms Plane.decomposition
#print axioms Plane.size
#print axioms Plane.stirling
#print axioms Plane.formula
#print axioms Plane.main
