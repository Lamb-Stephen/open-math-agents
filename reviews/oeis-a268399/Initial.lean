import Coeff
namespace Below
open PowerSeries
noncomputable section

theorem series : mk a = diag 4 := by
  ext n
  simp [diag,up,a]

theorem start (n : ℕ) (h : n < 5) : a n = 0 := by
  have e := congrArg (coeff n) (series.trans d4)
  rw [coeff_mk,mul_assoc,mul_comm,coeff_mul_X_pow',if_neg (by omega)] at e
  exact e

theorem first : a 5 = 14 ∧ a 6 = 70 := by
  rw [← coeff_mk 5 a,← coeff_mk 6 a,series,d4,mul_assoc]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc,coeff_succ_X_mul]
  simp only [coeff_one_mul,coeff_zero_eq_constantCoeff_apply,map_add,map_mul,
    ← map_ofNat (C : ℚ →+* PS) 5,← map_ofNat (C : ℚ →+* PS) 3]
  norm_num [Y,coeff_C,constantCoeff_C]

theorem printed : 8*X^2*mk a =
    -((-1+S+2*X)^2*(-1+S+X*(2*S+X+5*S*X-10*X^2))) := by
  rw [series]
  linear_combination 4*gf + (5*S*X^2+2*S*X+S+10*X^3-X^2-3)*radical
end
end Below
