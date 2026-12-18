import Geometric
import Mathlib.Probability.Distributions.Geometric
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open ProbabilityTheory
lemma exists_law (p : ℝ) (hp : 0<p) (hu : p≤1) :
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ Geo ν (fun x => x+1) p := by
  let r : unitInterval := ⟨p,hp.le,hu⟩
  let ν := geometricMeasure r
  have rp : r ≠ 0 := by intro w;have : p=0 := congrArg Subtype.val w;linarith
  refine ⟨ν,inferInstance,hp,hu,by fun_prop,by intro;omega,?_⟩
  intro t
  change ν.real {x : ℕ | t < x+1} = _
  induction t with
  | zero => simp [ν]
  | succ t ih =>
    have a : {x : ℕ | t < x+1} = {t} ∪ {x | t+1<x+1} := by ext;simp;omega
    have b : Disjoint ({t} : Set ℕ) {x | t+1<x+1} := by simp
    rw [a,measureReal_union b (by simp),geometricMeasure_real_singleton rp] at ih
    change (1-p)^t*p + ν.real {x : ℕ | t+1<x+1} = _ at ih
    rw [pow_succ];linarith
end
end Routes
