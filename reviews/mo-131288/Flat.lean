import Witnesses
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
namespace Oscillation
open Metric Set
variable {E F : Type*} [NormedAddCommGroup E] [ns : NormedSpace ℝ E]
  [ProperSpace E] [MetricSpace F] {U : Set E} {f : E → F} {M : ℝ}

include ns in
lemma expand_flat (hc : ContinuousOn f U) (hm : 0 ≤ M) (h : Witness U f M)
    (x : E) (r : ℝ) (hr : 0 < r) (sub : ball x (4*r) ⊆ U)
    (flat : ∀ z ∈ ball x r, f z = f x) :
    ∀ y ∈ ball x (2*r), f y = f x := by
  intro y hy
  by_contra neq
  have pos := dist_pos.mpr neq
  let δ := dist (f y) (f x) / (M+1)
  have dp : 0 < δ := by unfold δ; positivity
  have de : δ*(M+1) = dist (f y) (f x) := div_mul_cancel₀ _ (by positivity)
  have ub : closedBall x (2*r) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans sub
  let S := {w | w ∈ closedBall x (2*r) ∧ δ ≤ dist (f w) (f x)}
  have cs : IsClosed S := isClosed_closedBall.isClosed_le continuousOn_const
    ((continuous_id.dist (continuous_const (y := f x))).comp_continuousOn (hc.mono ub))
  have ks : IsCompact S :=
    (isCompact_closedBall x (2*r)).of_isClosed_subset cs (fun _ hw => hw.1)
  have ys : y ∈ S := ⟨ball_subset_closedBall hy,by nlinarith [mul_nonneg dp.le hm]⟩
  obtain ⟨w,hw,minimal⟩ := ks.exists_isMinOn ⟨y,ys⟩
    (show ContinuousOn (fun a => dist a x) S from (continuous_id.dist continuous_const).continuousOn)
  let t := dist w x
  have wt : t ≤ 2*r := mem_closedBall.mp hw.1
  have rt : r ≤ t := by
    by_contra! lt
    have a := hw.2
    rw [flat w lt,dist_self] at a
    linarith
  have tp : 0 < t := by linarith
  have sub' : closedBall x t ⊆ U := (closedBall_subset_closedBall wt).trans ub
  have ht : 0 < D f x t := by
    have hc' := hc.mono sub'
    rw [← closure_ball x tp.ne'] at hc'
    have w' : f w ∈ closure (f '' ball x t) :=
      hc'.image_closure (mem_image_of_mem f (by rw [closure_ball x tp.ne']; exact mem_closedBall.mpr le_rfl))
    obtain ⟨v,hv,dv⟩ := mem_closure_iff.mp w' δ dp
    have ne : v ≠ f x := by
      intro e
      rw [e] at dv
      exact hw.2.not_gt dv
    have hb := ((isCompact_closedBall x t).image_of_continuousOn
      (hc.mono sub')).isBounded.subset (image_mono (ball_subset_closedBall (x := x) (ε := t)))
    exact lt_of_lt_of_le (dist_pos.mpr ne)
      (dist_le_diam_of_mem hb hv (mem_image_of_mem f (mem_ball_self tp)))
  have test : Test U f x t := ⟨tp,(ball_subset_ball (by linarith)).trans sub,ht⟩
  obtain ⟨z,hz,hz'⟩ := h x t test y (ball_subset_ball (by linarith) hy)
  have zs : z ∈ S := ⟨closedBall_subset_closedBall wt (ball_subset_closedBall hz), by
    by_contra! lt
    nlinarith [mul_le_mul_of_nonneg_left lt.le hm]⟩
  exact (mem_ball.mp hz).not_ge (minimal zs)

end Oscillation
