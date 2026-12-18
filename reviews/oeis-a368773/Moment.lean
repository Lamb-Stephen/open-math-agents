import Gap
namespace Anti
noncomputable section
open PowerSeries

def y (i : ℕ) : PS := 2*F i - if i=0 then 1 else 0
lemma relation (i : ℕ) :
    (1+3*X^2)*y (i+1) = 2*X*(y i + y (i+2)) := by
  cases i <;> simp only [y, Nat.succ_ne_zero, if_false, if_true]
  · have e := side 0
    rw [if_pos rfl] at e
    linear_combination 2*e
  · rename_i i
    have e := side (i+1)
    rw [if_neg (by omega)] at e
    linear_combination 2*e

def W (i : ℕ) : PS := y i*y (i+2) - y (i+1)^2
lemma invariant (i : ℕ) : W i = W (i+1) := by
  apply mul_left_cancel₀ (show (2*X : PS) ≠ 0 by exact mul_ne_zero (by intro h; rw [show (2:PS)=1+1 by ring] at h; have := congrArg constantCoeff h; rw [map_add,map_one,map_zero] at this; norm_num at this) X_ne_zero)
  unfold W
  linear_combination y (i+1)*relation (i+1) - y (i+2)*relation i

lemma vanishes : W 0 = 0 := by
  have div (n : ℕ) : X^(n+1) ∣ W (n+1) := by
    have h (i : ℕ) (hi : n < i) : X^(n+1) ∣ y i := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [y,if_neg (by omega),sub_zero,two_mul,map_add,cf,small (by omega),add_zero]
    exact dvd_sub (dvd_mul_of_dvd_left (h _ (by omega)) _) (dvd_pow (h _ (by omega)) (by decide : 2 ≠ 0))
  have eq (m : ℕ) : W 0 = W m := by
    induction m with
    | zero => rfl
    | succ m ih => exact ih.trans (invariant m)
  ext n
  rw [eq (n+1),map_zero]
  exact X_pow_dvd_iff.mp (div n) n (by omega)

lemma quad : 4*X^2*F 0^2 - (1+3*X^2)*F 0 + 1 = 0 := by
  have e : (1+3*X^2)*y 1*y 0-2*X*y 0^2-2*X*y 1^2 = 0 := by
    have w := vanishes
    unfold W at w
    linear_combination y 0*relation 0 + 2*X*w
  simp only [y, Nat.succ_ne_zero, if_false, if_true, sub_zero] at e
  apply mul_left_cancel₀ (show (X^2-1 : PS) ≠ 0 by
    intro he
    have h := congrArg constantCoeff he
    simp at h)
  linear_combination X*e + ((1+3*X^2)*(2*F 0-1)-2*((1+X^2)*F 0-1+2*X*F 1))*base
end
end Anti
