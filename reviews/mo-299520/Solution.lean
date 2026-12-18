import Ramp
import Uniform
open Real Set Filter Topology
namespace Damping

def BoundedForcing (k C A : ℝ) : Prop :=
  ∃ B : ℝ, ∀ (T : ℝ) (p a : ℝ → ℝ),
    0 ≤ T → ContinuousOn p (Icc 0 T) → ContinuousOn a (Icc 0 T) →
    (∀ t ∈ Icc 0 T, 0 ≤ p t) →
    (∀ t ∈ Icc 0 T, 0 ≤ a t ∧ a t ≤ A) →
    (∀ t ∈ Icc 0 T, p t ≤ a t + C * I k p t) →
    ∀ t ∈ Icc 0 T, p t ≤ B

theorem main (k C A : ℝ) (hk : 0 < k) (hc : 0 < C) (ha : 0 ≤ A) :
    BoundedForcing k C A ↔ 4*C*A ≤ k^2 := by
  constructor
  · rintro ⟨B,h⟩
    by_contra! hbad
    have ap : 0 < A := by
      exact lt_of_le_of_ne ha (by intro z;rw [← z] at hbad;nlinarith)
    obtain ⟨p,hp,hn,hi,hu⟩ := unbounded hk hc ap hbad
    obtain ⟨t,ht,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and (hu.eventually
      (eventually_gt_atTop B))).exists
    exact (not_lt_of_ge (h t p (fun _ => A) ht hp.continuousOn continuousOn_const
      (fun u _ => hn u) (fun _ _ => ⟨ha,le_rfl⟩) (fun u hu => hi u hu.1)
      t ⟨ht,le_rfl⟩)) hb
  · intro h
    let D := k^2 / (4*C)
    have hD : 0 < D := by unfold D;positivity
    have he : 4*C*D = k^2 := by unfold D;field_simp
    have hd : A ≤ D := le_of_mul_le_mul_left (h.trans he.ge) (by positivity)
    refine ⟨2*D,?_⟩
    intro T p a _ hp _ hn hj hi t ht
    exact (critical hk hc hD hp hn hi (fun u hu => (hj u hu).2.trans hd) he.le t ht).le
end Damping
#print axioms Damping.main
#print axioms Damping.barrier
#print axioms Damping.critical
#print axioms Damping.unbounded
