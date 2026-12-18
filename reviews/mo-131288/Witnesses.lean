import Osc

open Metric Set
namespace Oscillation
variable {E F : Type*} [NormedAddCommGroup E] [MetricSpace F]
variable {U : Set E} {f : E → F} {M : ℝ}

lemma point (h : Doubles U f M) (hm : 0 ≤ M) : Witness U f (4*M) := by
  intro x r ht y hy
  obtain ⟨hb,hd⟩ := h x r ht
  have p := ht.2.2
  have ex : ∃ z ∈ ball x r, D f x r / 4 < dist (f z) (f x) := by
    by_contra! he
    have a : D f x r ≤ D f x r / 2 := by
      apply diam_le_of_forall_dist_le (by positivity)
      rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
      linarith [he z hz,he w hw,dist_triangle (f z) (f x) (f w),dist_comm (f x) (f w)]
    linarith
  obtain ⟨z,hz,he⟩ := ex
  refine ⟨z,hz,?_⟩
  have hx : x ∈ ball x (2*r) := mem_ball_self (by linarith [ht.1])
  apply (dist_le_diam_of_mem hb (mem_image_of_mem f hy) (mem_image_of_mem f hx)).trans
  apply ((div_le_iff₀ p).mp hd).trans
  linarith [mul_le_mul_of_nonneg_left he.le hm]

variable [ProperSpace E]

lemma bounded_inner (hc : ContinuousOn f U) {x : E} {r : ℝ} (ht : Test U f x r) :
    Bornology.IsBounded (f '' ball x r) := by
  have sub : closedBall x r ⊆ U :=
    (closedBall_subset_ball (by linarith [ht.1])).trans ht.2.1
  exact ((isCompact_closedBall x r).image_of_continuousOn (hc.mono sub)).isBounded.subset
    (image_mono ball_subset_closedBall)

lemma of_point (hc : ContinuousOn f U) (hm : 0 ≤ M) (h : Witness U f M) :
    Doubles U f (2*M) := by
  intro x r ht
  apply center ht
  intro y hy
  obtain ⟨z,hz,hz'⟩ := h x r ht y hy
  exact hz'.trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem (bounded_inner hc ht)
    (mem_image_of_mem f hz) (mem_image_of_mem f (mem_ball_self ht.1))) hm)

theorem point_iff (hc : ContinuousOn f U) :
    (∃ M ≥ 0, Doubles U f M) ↔ ∃ M ≥ 0, Witness U f M := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact ⟨_,by positivity,point h hm⟩
  rintro ⟨M,hm,h⟩
  exact ⟨_,by positivity,of_point hc hm h⟩

end Oscillation
