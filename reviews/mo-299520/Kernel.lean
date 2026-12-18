import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- The integral definitions and the continuity argument adapt PR 59473
-- by @marcusbuffett, Apache-2.0. Here the time window can start anywhere.
namespace Damping
open MeasureTheory Set Real
noncomputable section
def K (k : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  ∫ u in 0..t, exp (-(k*(t-u))) * p u
def I (k : ℝ) (p : ℝ → ℝ) := K k (fun u => p u * K k p u)
def J (k L : ℝ) := (1 - exp (-(k*L))) / k
variable {k L t T : ℝ} {p : ℝ → ℝ}

lemma cont (k : ℝ) (ht : 0 ≤ T) (hp : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (K k p) (Icc 0 T) := by
  have he : ∀ u : ℝ, K k p u = exp (-(k*u)) * ∫ s in 0..u, exp (k*s) * p s := by
    intro u
    rw [K, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp
    rw [← mul_assoc, ← exp_add]
    congr 2;ring
  rw [funext he]
  have hg : ContinuousOn (fun s : ℝ => exp (k*s)*p s) (Icc 0 T) :=
    (by fun_prop : Continuous (fun s : ℝ => exp (k*s))).continuousOn.mul hp
  have hi := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    (hg.intervalIntegrable_of_Icc ht) (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 T)
  rw [uIcc_of_le ht] at hi
  exact (by fun_prop : Continuous (fun s : ℝ => exp (-(k*s)))).continuousOn.mul hi

lemma kernel (hk : 0 < k) (t L b : ℝ) :
    (∫ u in t-L..t, exp (-(k*(t-u))) * b) = J k L * b := by
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have d (x : ℝ) : HasDerivAt (fun u => exp (-(k*(t-u))) / k)
      (exp (-(k*(t-x)))) x := by
    have h := (((((hasDerivAt_const x t).sub (hasDerivAt_id' x)).const_mul k).neg).exp).div_const k
    have e : exp (-(k*(t-x))) * -(k*(0-1)) / k = exp (-(k*(t-x))) := by
      field_simp; ring
    rw [← e]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((by fun_prop : Continuous (fun u => exp (-(k*(t-u))))).intervalIntegrable _ _)]
  simp [J,sub_div]

lemma pos (hk : 0 < k) (hl : 0 ≤ L) : 0 ≤ J k L :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hk.le

lemma small (hk : 0 < k) (L : ℝ) : J k L < 1/k :=
  (div_lt_div_iff_of_pos_right hk).mpr (by linarith [exp_pos (-(k*L))])
end
end Damping
