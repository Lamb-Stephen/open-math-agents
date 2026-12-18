import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
namespace Rows
open PowerSeries
noncomputable section
abbrev PS := PowerSeries ℚ

lemma rootExists : ∃ s : PS, s^2 = 1-2*X-3*X^2 ∧ constantCoeff s = 1 := by
  let z : PS := -2*X-3*X^2
  let f := binomialSeries ℚ (1/2:ℚ)
  have hz : HasSubst z := HasSubst.of_constantCoeff_zero' (by simp [z])
  have h : (subst z f)^2 = 1-2*X-3*X^2 := by
    unfold f
    rw [← subst_pow hz,sq,← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat,pow_one,
      ← coe_substAlgHom hz,map_add,map_one,substAlgHom_X]
    unfold z
    ring
  have e := congrArg constantCoeff h
  simp only [map_pow,map_sub,map_mul,constantCoeff_X,map_one] at e
  simp at e
  rcases e with h1|h1
  · exact ⟨_,h,h1⟩
  · exact ⟨-(subst z f),by rw [neg_sq,h],by rw [map_neg,h1,neg_neg]⟩

lemma smallRoot : ∃ q : PS, q = X + X*q + X*q^2 := by
  obtain ⟨s,hs,hc⟩ := rootExists
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr (show constantCoeff (1-X-s) = 0 by simp [hc])
  let q := C (1/2:ℚ) * g
  have h : s = 1-X-2*X*q := by
    have c : 2*C (1/2:ℚ) = 1 := by rw [← map_ofNat C,← map_mul]; norm_num
    unfold q
    linear_combination -hg + X*g*c
  refine ⟨q,?_⟩
  rw [h] at hs
  have hn : (4:PS) ≠ 0 := by
    intro he
    rw [← map_ofNat C] at he
    have := congrArg constantCoeff he
    norm_num at this
  apply mul_left_cancel₀ (mul_ne_zero hn X_ne_zero)
  linear_combination -hs
end
end Rows
