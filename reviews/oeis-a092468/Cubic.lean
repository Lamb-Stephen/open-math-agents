import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
namespace Ratio
open Real Set
noncomputable section

def L : ℝ :=
  (73 + 6 * √87) ^ (1 / 3 : ℝ) / 3 + 13 / (3 * (73 + 6 * √87) ^ (1 / 3 : ℝ)) + 7 / 3

lemma cardano : 4 < L ∧ L^3-7*L^2+12*L-8=0 := by
  let u : ℝ := (73 + 6*√87) ^ (1/3 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have h : u^3 = 73 + 6*√87 := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  let w : ℝ := 13/u
  have p : u*w = 13 := by unfold w; field_simp
  have hw : w^3 = 73-6*√87 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu.ne')
    rw [← mul_pow,p,h]
    linear_combination 36*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 87)
  have E : L = (u+w+7)/3 := by
    change u/3 + 13/(3*u) + 7/3 = (u+13/u+7)/3
    field_simp
  rw [E]
  constructor
  · have hw' : 0 < w := by unfold w; positivity
    nlinarith [sq_nonneg (u-w)]
  · linear_combination (h + hw + 3*(u+w)*p)/27

lemma root : ∃ l : ℝ, 1.6956 ≤ l ∧ l ≤ 1.7 ∧ l^3=l^2+2 ∧ l^3=L := by
  let f := fun x : ℝ => x^3 - x^2 - 2
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨l,hl,e⟩ := intermediate_value_Icc (by norm_num : (1.6956:ℝ) ≤ 1.7)
    hc.continuousOn (show (0:ℝ) ∈ Icc (f 1.6956) (f 1.7) by norm_num [f])
  have lo := hl.1
  have hi := hl.2
  have a : l^3=l^2+2 := by unfold f at e; linarith
  refine ⟨l,lo,hi,a,?_⟩
  have t : 4 < l^3 := by nlinarith
  have b : (l^3)^3 - 7*(l^3)^2 + 12*l^3 - 8 = 0 := by
    calc
      _ = (l^3-2)^3-(l^3)^2 := by ring
      _ = 0 := by rw [show l^3-2=l^2 by linarith]; ring
  obtain ⟨c,d⟩ := cardano
  have pos : 0 < (l^3)^2 + l^3*L + L^2 - 7*(l^3+L) + 12 := by
    nlinarith [sq_nonneg (l^3-4),sq_nonneg (L-4),mul_pos (sub_pos.mpr c) (sub_pos.mpr t)]
  apply mul_left_cancel₀ pos.ne'
  linear_combination b-d
end
end Ratio
