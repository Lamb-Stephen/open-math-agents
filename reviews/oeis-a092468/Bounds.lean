import Pair
namespace Ratio
open Finset
noncomputable section
lemma lo (n : ℕ) : v (3*n) ≤ 2*A n + ((n:ℝ)+1)^2*(1/ρ)^n := by
  have b (s : ℕ) (hs : s ∈ range (n+1)) :
      term (3*n) s ≤ 2*part n s + ((n:ℝ)+1)*(1/ρ)^n := by
    have h := sum_le_sum (s:=range (s+1)) (fun j hj =>
      lower n s j (Nat.le_of_lt_succ (mem_range.mp hs)) (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [allJ,sum_add_distrib,sum_add_distrib,reflect,sum_const,card_range,nsmul_eq_mul] at h
    rw [two_mul]
    apply h.trans
    push_cast
    have hp := rho
    simp only [mem_range] at hs
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add
      (Nat.cast_le.mpr (by omega : s ≤ n)) le_rfl) (by positivity))
  have e := sum_le_sum b
  rw [← total,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at e
  push_cast at e
  rw [A,sq,mul_assoc ((n:ℝ)+1)]
  exact e

lemma hi (n : ℕ) : 2*A n ≤ v (3*n) + δ n*v (3*n) := by
  have b (s : ℕ) (hs : s ∈ range (n+1)) :
      2*part n s ≤ term (3*n) s + δ n*term (3*n) s := by
    have h := sum_le_sum (s:=range (s+1)) (fun j hj =>
      upper n s j (Nat.le_of_lt_succ (mem_range.mp hs)) (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [sum_add_distrib,reflect,sum_add_distrib,allJ,sum_ite_eq',
      if_pos (mem_range.mpr (by omega))] at h
    rw [two_mul]
    exact h
  rw [A,total,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum b
end
end Ratio
