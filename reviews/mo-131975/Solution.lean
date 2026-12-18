import Witness
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
namespace Smooth
open Finset
noncomputable section

open scoped ContDiff

theorem main : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ n : ℕ, 0<n → dividedDifference (fun i => f ((i:ℝ)/n))
      (fun i => (i:ℝ)/n) n 0 = 0) ∧
    ¬ ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, p.eval x = f x := by
  obtain ⟨g⟩ := exists_plan
  refine ⟨g.F,g.smooth,g.equations,?_⟩
  rintro ⟨p,h⟩
  have z : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (by norm_num : (1:ℝ)/2 < 1)).mono ?_
    intro x hx
    exact (h x ⟨by linarith [hx.1],hx.2⟩).trans (g.flat hx.1)
  obtain ⟨x,hx,e⟩ := g.nonzero
  have u := h x hx
  rw [z,Polynomial.eval_zero,e] at u
  exact zero_ne_one u

theorem counterexample (N : ℕ) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧
      (∀ m : ℕ, 0 < m → dividedDifference (fun i => f ((i : ℝ) / (N + m : ℝ)))
        (fun i => (i : ℝ) / (N + m : ℝ)) (N + m) 0 = 0) ∧
      ¬ ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x = f x := by
  obtain ⟨f,h,c,q⟩ := main
  refine ⟨f,h.continuous.continuousOn,?_,?_⟩
  · intro m hm
    simpa only [Nat.cast_add] using c (N+m) (by omega)
  · rintro ⟨p,_,r⟩
    exact q ⟨p,r⟩
#print axioms main
#print axioms counterexample
#print axioms Plan.smooth
#print axioms Plan.equations
end
end Smooth
