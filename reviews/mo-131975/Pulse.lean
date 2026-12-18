import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
namespace Smooth
open Finset
noncomputable section

open scoped ContDiff
def B : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
lemma B0 : B 0 = 1 := B.one_of_mem_closedBall (by
  rw [Metric.mem_closedBall,dist_self];exact B.rIn_pos.le)
lemma far {x : ℝ} (h : B x ≠ 0) : |x| < 1 := by
  by_contra! p
  apply h
  apply B.zero_of_le_dist
  change (1:ℝ) ≤ dist x 0
  simpa [Real.dist_eq] using p

def pulse (n k : ℕ) (x : ℝ) := B (4*(n:ℝ)^2*x-4*n*k)
lemma pulseBound (n k : ℕ) (x : ℝ) : |pulse n k x| ≤ 1 := by
  unfold pulse
  rw [abs_of_nonneg B.nonneg]
  exact B.le_one
lemma peak {n : ℕ} (hn : 0<n) (k : ℕ) : pulse n k ((k:ℝ)/n) = 1 := by
  unfold pulse
  have p : (n:ℝ) ≠ 0 := by positivity
  rw [show 4*(n:ℝ)^2*(k/n)-4*n*k=0 by field_simp;ring,B0]

lemma smooth_pulse (n k : ℕ) : ContDiff ℝ ∞ (pulse n k) := by
  unfold pulse
  exact B.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma derivative_constant (r : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n k x, ‖iteratedFDeriv ℝ r (pulse n k) x‖ ≤ C*(n:ℝ)^(2*r) := by
  obtain ⟨c,h⟩ := (B.hasCompactSupport.iteratedFDeriv (𝕜:=ℝ) r).exists_bound_of_continuous
    ((show ContDiff ℝ r B from B.contDiff).continuous_iteratedFDeriv (m:=r) le_rfl)
  refine ⟨(|c|+1)*4^r,by positivity,?_⟩
  intro n k x
  let f := fun t : ℝ => B (t - 4*n*k)
  have sm : ContDiff ℝ r f := B.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv r (fun t => f ((4*n^2)*t)) x‖ ≤ _
  rw [iteratedDeriv_comp_const_mul sm]
  unfold f
  rw [iteratedDeriv_comp_sub_const,norm_mul,norm_pow,Real.norm_of_nonneg (by positivity),
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (mul_le_mul_of_nonneg_left
    ((h _).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (by positivity : (0:ℝ) ≤ (4*(n:ℝ)^2)^r)).trans ?_
  rw [mul_pow,← pow_mul];exact le_of_eq (by ring)
end
end Smooth
