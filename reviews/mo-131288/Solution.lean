import Propagation
namespace Oscillation
open Metric Set
variable {E F : Type*} [NormedAddCommGroup E] [ns : NormedSpace ℝ E]
  [MetricSpace F] {U : Set E} {f : E → F}

/-- No diameters, suprema, or exceptional balls in this condition. -/
def Three (U : Set E) (f : E → F) (M : ℝ) :=
  ∀ x r, 0 < r → ball x (2*r) ⊆ U → ∀ y ∈ ball x (2*r),
    ∃ z ∈ ball x r, dist (f y) (f x) ≤ M * dist (f z) (f x)

include ns in
theorem nearby (U : Set E) (f : E → F) :
    (∃ M ≥ 0, Doubles U f M) ↔ ∃ M ≥ 0, Adjacent U f M := by
  constructor
  · rintro ⟨M,p,h⟩
    exact ⟨M,p,adjacent h⟩
  rintro ⟨M,p,h⟩
  exact ⟨_,by positivity,from_adjacent h⟩

variable [ProperSpace E]

include ns in
theorem strong (hc : ContinuousOn f U) {M : ℝ} (hm : 0 ≤ M) (h : Doubles U f M) :
    Three U f (4*M) := by
  have w := point h hm
  intro x r hr sub y hy
  by_cases a : 0 < D f x r
  · exact w x r ⟨hr,sub,a⟩ y hy
  have ub : closedBall x r ⊆ U := (closedBall_subset_ball (by linarith)).trans sub
  have hb : Bornology.IsBounded (f '' ball x r) :=
    ((isCompact_closedBall x r).image_of_continuousOn (hc.mono ub)).isBounded.subset
      (image_mono ball_subset_closedBall)
  have flat : ∀ z ∈ ball x r, f z = f x := by
    intro z hz
    exact dist_le_zero.mp ((dist_le_diam_of_mem hb (mem_image_of_mem f hz)
      (mem_image_of_mem f (mem_ball_self hr))).trans (le_of_not_gt a))
  have e := propagate hc (by positivity) w x r _ hr sub flat y hy
  exact ⟨x,mem_ball_self hr,by simp [e]⟩

include ns in
theorem main (hc : ContinuousOn f U) :
    (∃ M ≥ 0, Doubles U f M) ↔ ∃ M ≥ 0, Three U f M := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact ⟨_,by positivity,strong hc hm h⟩
  rintro ⟨M,hm,h⟩
  exact (point_iff hc).mpr ⟨M,hm,fun x r ht => h x r ht.1 ht.2.1⟩

end Oscillation
#print axioms Oscillation.main
#print axioms Oscillation.strong
#print axioms Oscillation.nearby
#print axioms Oscillation.propagate
#print axioms Oscillation.of_point
