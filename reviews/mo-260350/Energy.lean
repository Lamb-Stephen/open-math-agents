import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Ratios
open ZMod AddChar Finset
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def wave (S : Finset (ZMod p)) (a x : ZMod p) : ℂ :=
  ∑ y ∈ S, stdAddChar (a*y*x)

lemma orth (t : ZMod p) :
    ∑ x : ZMod p, stdAddChar (t*x) = if t=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

lemma energy (S : Finset (ZMod p)) (a : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, ‖wave S a x‖^2 = (S.card:ℝ)*p := by
  have e : ∑ x : ZMod p, wave S a x * conj (wave S a x) = (S.card:ℂ)*p := by
    unfold wave
    simp only [map_sum,sum_mul_sum,← map_neg_eq_conj,← map_add_eq_mul,← sub_eq_add_neg,← sub_mul]
    rw [sum_comm]
    calc
      _ = ∑ _y ∈ S, (p:ℂ) := by
        apply sum_congr rfl
        intro y hy
        rw [sum_comm]
        simp_rw [orth, sub_eq_zero, mul_right_inj' ha]
        simp [hy]
      _ = _ := by simp
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at e
  exact_mod_cast e
end
end Ratios
