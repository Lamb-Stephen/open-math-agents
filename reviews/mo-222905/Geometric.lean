import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Geo (μ : Measure Ω) (X : Ω → ℕ) (p : ℝ) : Prop where
  pos : 0 < p
  le : p ≤ 1
  measurable : Measurable X
  one : ∀ w, 1 ≤ X w
  tail : ∀ t : ℕ, μ.real {w | t < X w} = (1-p)^t

variable {p : ℝ} {X : Ω → ℕ}

lemma excess (h : Geo μ X p) (t : ℕ) :
    (∫ w, ((X w-t:ℕ):ℝ) ∂μ) = (1-p)^t / p := by
  let s (i : ℕ) := {w | t+i < X w}
  let f (i : ℕ) := (s i).indicator (1 : Ω → ℝ)
  have ms (i : ℕ) : MeasurableSet (s i) :=
    measurableSet_lt measurable_const h.measurable
  have iF (i : ℕ) : Integrable (f i) μ :=
    (integrable_const (1:ℝ)).indicator (ms i)
  have val (i : ℕ) : (∫ w, f i w ∂μ) = (1-p)^t*(1-p)^i := by
    rw [integral_indicator_one (ms i),← pow_add]
    exact h.tail _
  have total : HasSum (fun i => ∫ w, f i w ∂μ) ((1-p)^t/p) := by
    simp_rw [val]
    have a := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h.le)
      (show 1-p<1 by linarith [h.pos])).mul_left ((1-p)^t)
    rwa [sub_sub_cancel,← div_eq_mul_inv] at a
  have norm : Summable (fun i => ∫ w, ‖f i w‖ ∂μ) := by
    have nn (i : ℕ) (w : Ω) : 0 ≤ f i w := by simp [f,Set.indicator];split <;> norm_num
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (nn _ _)]
    exact total.summable
  have point (w : Ω) : (∑' i, f i w) = ((X w-t:ℕ):ℝ) := by
    rw [tsum_eq_sum (s:=range (X w-t))]
    · have e : ∀ i ∈ range (X w-t), f i w = 1 := by
        intro i hi
        have r : w ∈ s i := by change t+i < X w;have := mem_range.mp hi;omega
        exact Set.indicator_of_mem r _
      rw [sum_congr rfl e];simp
    · intro i hi
      have r : w ∉ s i := by change ¬ t+i < X w;simp at hi;omega
      exact Set.indicator_of_notMem r _
  have a := (hasSum_integral_of_summable_integral_norm iF norm).unique total
  simp_rw [point] at a
  exact a

lemma mean (h : Geo μ X p) : (∫ w, (X w:ℝ) ∂μ) = 1/p := by simpa using excess h 0

lemma integrable (h : Geo μ X p) : Integrable (fun w => (X w:ℝ)) μ := by
  by_contra u
  have b := mean h
  rw [integral_undef u] at b
  exact (one_div_pos.mpr h.pos).ne b
end
end Routes
