import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Waves
import Shift
namespace SeriesProblem
open Complex
noncomputable section

theorem main {r : ℕ} (b : Fin r → ℂ) :
    ∃ a, Solves bin a ∧ ∀ j : Fin r, a j.val = b j := by
  obtain ⟨d,hd⟩ := prescribe 0 b
  exact ⟨waves 0 d, fun n => by simpa using waves_eigen 0 d n, hd⟩

def strictBin (m n : ℕ) : ℂ := if m = 0 then 0 else bin m n

theorem strict {r : ℕ} (b : Fin r → ℂ) :
    ∃ a, Solves strictBin a ∧ ∀ j : Fin r, a j.val = b j := by
  let w := (Real.log 2 : ℂ)
  obtain ⟨d,hd⟩ := prescribe w b
  refine ⟨waves w d, ?_, hd⟩
  intro n
  have he : exp w = 2 := by
    rw [show w = (Real.log 2 : ℂ) from rfl, ← ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have H := (waves_eigen w d n).sub (hasSum_ite_eq (0:ℕ) (waves w d n))
  rw [he,two_mul,add_sub_cancel_right] at H
  apply H.congr_fun
  intro m
  by_cases h : m = 0
  · subst m
    simp [strictBin, bin]
  simp [strictBin,h]
end
end SeriesProblem

#print axioms SeriesProblem.main
#print axioms SeriesProblem.strict
#print axioms SeriesProblem.effective
#print axioms SeriesProblem.iff_halts
#print axioms SeriesProblem.undecidable
