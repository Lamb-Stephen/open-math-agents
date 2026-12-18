import SamplingBound
import Mathlib.Tactic.FinCases
namespace Sampling
open Finset Matrix Polynomial
noncomputable section

def ex (i : ℕ) : ℂ := if i<2 then 1 else -1
def s2 (i : Fin 2) : ℝ := if i.val=0 then 2 else 0
def s4 (i : Fin 4) : ℝ := if i.val<2 then 2*Real.sqrt 2 else 0

lemma v4 : variation 4 ex = 4 := by
  norm_num [variation,ex,sum_range_succ,Complex.norm_def,Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_nonneg 4]

lemma two : spectrum 2 (old ex) s2 := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    unfold s2
    split_ifs <;> first | norm_num; done | omega
  · intro i
    unfold s2;split <;> norm_num
  · have e : IsPrimitiveRoot (Complex.I^2) 2 :=
      Complex.isPrimitiveRoot_I.pow (by decide) rfl
    rw [gram_spectrum _ (by decide) _ _ e]
    norm_num [Fin.prod_univ_succ,transform,ex,old,s2,sum_range_succ,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    <;> norm_num [map_ofNat, map_natCast] <;> ring

lemma four : spectrum 4 ex s4 := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    unfold s4
    split_ifs <;> first | exact le_rfl | positivity | omega
  · intro i
    unfold s4;split <;> positivity
  · rw [gram_spectrum _ (by decide) _ _ Complex.isPrimitiveRoot_I]
    norm_num [Fin.prod_univ_succ,transform,ex,s4,sum_range_succ,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul], show (-Complex.I)^3 = Complex.I by rw [pow_succ,neg_sq,Complex.I_sq,neg_one_mul,neg_neg], Complex.I_mul_I,mul_pow,Real.sq_sqrt]
    <;> norm_num [map_ofNat, map_natCast] <;> ring

theorem sharp : spectrum 2 (old ex) s2 ∧ spectrum 4 ex s4 ∧
    0 < variation 4 ex ∧ |s4 1 - 2*s2 1| = variation 4 ex / Real.sqrt 2 := by
  refine ⟨two,four,by rw [v4];norm_num,?_⟩
  rw [v4]
  norm_num [s4,s2]
  rw [abs_of_nonneg (by positivity),eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
end
end Sampling
