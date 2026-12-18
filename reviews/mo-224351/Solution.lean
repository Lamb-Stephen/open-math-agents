import Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Simsun
open Real Filter Topology

lemma logsmall : Tendsto (fun p : ℕ => (log p)^2 / (p:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  simp only [rpow_two,rpow_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

lemma term (x : ℝ) (p : ℕ) (hp : 1 < (p:ℝ)) (hl : 4 ≤ log p)
    (ht : (log p)^2 / (p:ℝ) < x^2 / (8 * exp 7)) :
    1 ≤ x^(2*p) / (2*p).factorial * A p := by
  have pp : 0 < (p:ℝ) := by linarith
  have lp : 0 < log p := by linarith
  have b : (2*(p:ℝ))^2 ≤ x^2*(scale p / (2 * exp 7)) := by
    unfold scale u
    field_simp
    rw [div_lt_div_iff₀ pp (by positivity)] at ht
    nlinarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (2*(p:ℝ))^(2*p) := by exact_mod_cast Nat.factorial_le_pow (2*p)
    _ = ((2*(p:ℝ))^2)^p := pow_mul _ _ _
    _ ≤ (x^2*(scale p / (2 * exp 7)))^p := by gcongr
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_left (lower p hp hl) (by rw [pow_mul]; positivity)

theorem convergence (x : ℝ) :
    Summable (fun p : ℕ => x^(2*p) / (2*p).factorial * A p) ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hcast : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have e := (h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
      ((hcast.eventually (eventually_gt_atTop 1)).and
        (((tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 4)).and
          (logsmall.eventually (gt_mem_nhds (by positivity : (0:ℝ)<x^2/(8*exp 7))))))
    obtain ⟨p,ha,hb,hc,hd⟩ := e.exists
    exact (not_lt_of_ge (term x p hb hc hd)) ha
  · rintro rfl
    apply summable_of_ne_finset_zero (s := {0})
    intro p hp
    simp at hp
    simp [zero_pow (by omega : 2*p ≠ 0)]
end Simsun
#print axioms Simsun.bounds
#print axioms Simsun.convergence
