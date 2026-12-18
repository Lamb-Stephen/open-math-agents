import Family
import Upper
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Ratios

theorem noConstant (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ 0 < p/2 ∧ ∃ S : Finset (ZMod p), 0 ∉ S ∧
      c*p/((p/2:ℕ):ℝ) < (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ m : ℕ, m ≤ p/2 → y ≠ (m:ZMod p)*x := by
  obtain ⟨t,ht⟩ := exists_nat_gt (3*c)
  obtain ⟨p,hp,h,S,hz,g,e⟩ := halfExamples t (N+2)
  have u : 0 < p/2 := by omega
  have b : (p:ℝ) ≤ 3*((p/2:ℕ):ℝ) := by exact_mod_cast (show p ≤ 3*(p/2) by omega)
  refine ⟨p,hp,by omega,u,S,hz,?_,e⟩
  rw [g,div_lt_iff₀ (by exact_mod_cast u)]
  linarith only [mul_le_mul_of_nonneg_left b hc,
    mul_lt_mul_of_pos_right ht (show (0:ℝ)<(p/2:ℕ) by exact_mod_cast u)]

end Ratios
#print axioms Ratios.upper
#print axioms Ratios.noConstant
#print axioms Ratios.large
