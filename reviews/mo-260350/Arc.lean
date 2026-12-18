import Bilinear
namespace Ratios
open ZMod AddChar Finset Real
variable {p : ℕ} [Fact p.Prime]

lemma upper_arc (t : ZMod p) (h : p/2 < t.val) : (stdAddChar t).im ≤ 0 := by
  rw [stdAddChar_apply,toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have a : (1:ℝ) ≤ 2*(t.val/(p:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact_mod_cast (show p ≤ 2*t.val by omega)
  have b : t.val/(p:ℝ) ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast (ZMod.val_lt t).le)
  rw [← Real.sin_sub_two_pi]
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
  · linarith [mul_le_mul_of_nonneg_left b pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left a pi_pos.le]

lemma unit_norm (t : ZMod p) : ‖stdAddChar t‖ = 1 := by
  rw [stdAddChar_apply,Circle.norm_coe]

lemma scoreHigh (t : ZMod p) (h : p/2 < t.val) : 1 ≤ score t := by
  have e := Complex.sq_norm (stdAddChar t)
  rw [unit_norm,Complex.normSq_apply] at e
  have u := (abs_le.mp ((Complex.abs_im_le_norm _).trans (unit_norm t).le)).1
  rw [score,two_mul,map_add_eq_mul,Complex.mul_re]
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) (upper_arc t h)]

lemma scoreLow (t : ZMod p) : -3 ≤ score t := by
  have u := (abs_le.mp ((Complex.abs_im_le_norm _).trans (unit_norm t).le)).2
  have v := (abs_le.mp ((Complex.abs_re_le_norm _).trans (unit_norm (2*t)).le)).1
  unfold score
  linarith
end Ratios
