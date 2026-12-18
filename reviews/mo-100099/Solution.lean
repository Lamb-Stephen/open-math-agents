import Histogram
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

namespace Mentor
open Finset Filter Topology
noncomputable section

def average (b : ℕ → Bool) (T : ℕ) : ℝ := (mass b T : ℝ) / T

lemma later (r : ℕ) : r < time r := by
  have h : r < 16^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  unfold time
  omega

lemma extremes (K : ℕ) :
    (∃ T ≥ K, (15:ℝ)/32 ≤ average schedule T / T) ∧
    (∃ T ≥ K, average schedule T / T ≤ (5:ℝ)/16) := by
  constructor
  · let r := 2*K
    have h := later r
    refine ⟨time r, by unfold r at *;omega, ?_⟩
    have p : (0:ℝ) < time r := by exact_mod_cast (show 0 < time r by omega)
    have a : (15:ℝ) * (time r : ℝ)^2 ≤ 32 * mass schedule (time r) := by
      exact_mod_cast high r (by unfold r;omega)
    unfold average
    field_simp
    linarith
  · let r := 2*K+1
    have h := later r
    refine ⟨time r, by unfold r at *;omega, ?_⟩
    have p : (0:ℝ) < time r := by exact_mod_cast (show 0 < time r by omega)
    have a : (16:ℝ) * mass schedule (time r) ≤ 5 * (time r : ℝ)^2 := by
      exact_mod_cast low r (by unfold r;omega)
    unfold average
    field_simp
    linarith

theorem main (c : ℝ) : ¬ Tendsto (fun T : ℕ => average schedule T / T) atTop (𝓝 c) := by
  intro h
  by_cases e : c < 15/32
  · obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds e))
    obtain ⟨T,ht,u⟩ := (extremes K).1
    exact u.not_gt (hK T ht)
  have l : (5:ℝ)/16 < c := by linarith
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds l))
  obtain ⟨T,ht,u⟩ := (extremes K).2
  exact u.not_gt (hK T ht)

end
end Mentor
#print axioms Mentor.lag
#print axioms Mentor.distance
#print axioms Mentor.growth
#print axioms Mentor.extremes
#print axioms Mentor.main
#print axioms Mentor.evolution
#print axioms Mentor.finalCount
#print axioms Mentor.thin
