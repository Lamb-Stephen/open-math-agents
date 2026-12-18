import Radical
namespace Anti
open PowerSeries
noncomputable section

lemma readB (n : ℕ) : a n = coeff (n+1) (B-1+X)/4 := by
  rw [B, show 1-X+4*X*H-1+X = X*(C (4:ℚ)*H) by rw [map_ofNat]; ring,
    coeff_succ_X_mul,coeff_C_mul,H,coeff_mk]
  ring

lemma recurrence (n : ℕ) (h : 4 ≤ n) :
    ((n:ℚ)+1)*a n - 3*a (n-1) + (11-10*(n:ℚ))*a (n-2) +
    3*a (n-3) + 9*((n:ℚ)-4)*a (n-4) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  have e := congrArg (coeff (k+4)) ode
  cases k <;> simp [readB,mul_sub,mul_add,← map_ofNat C,← mul_assoc,coeff_mul_X_pow',
    mul_comm _ (C _),coeff_derivative,coeff_X,coeff_one] at e ⊢ <;>
    linear_combination e / 8

theorem main :
    (constantCoeff R = 1 ∧ R^2 = (1-X^2)*(1-9*X^2)) ∧
    H*((1-X)*(1-3*X)+R) = 2*(1-X) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n:ℚ)+1)*a n - 3*a (n-1) + (11-10*(n:ℚ))*a (n-2) +
      3*a (n-3) + 9*((n:ℚ)-4)*a (n-4) = 0) := by
  refine ⟨⟨normalized, root.trans (by ring)⟩, ?_,recurrence⟩
  apply mul_left_cancel₀ (show 4*X*(1-3*X : PS) ≠ 0 by
    intro e
    have he := congrArg (coeff 1) e
    rw [show 4*X*(1-3*X : PS) = X*(C (4:ℚ)*(1-3*X)) by rw [map_ofNat]; ring] at he
    rw [coeff_succ_X_mul,coeff_C_mul] at he
    norm_num at he)
  have r := root
  unfold R B at r ⊢
  linear_combination r
#print axioms Anti.main
#print axioms Anti.recurrence
end
end Anti
