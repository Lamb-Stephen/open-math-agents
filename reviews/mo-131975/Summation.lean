import Pulse
import Functional
import Decay
namespace Smooth
open Finset
noncomputable section

open Filter
open scoped ContDiff

lemma eventual_bound (r : ℕ) {C : ℝ} (pos : 0 < C) :
    ∀ᶠ n : ℕ in atTop, limitA n * (C*(n:ℝ)^(2*r)) ≤ 1/(n:ℝ)^2 := by
  filter_upwards [dom (2*r+3) (2*C) (by positivity),eventually_ge_atTop 1] with n h p
  have pn : 0 < (n:ℝ) := by positivity
  unfold limitA
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ h
  rw [pow_add]
  have v := pow_le_pow_left₀ pn.le (show (n:ℝ) ≤ n+1 by simp) (2*r)
  calc
    _ ≤ 2*((n:ℝ)+1)*(C*(n+1:ℝ)^(2*r))*(n+1:ℝ)^2 := by gcongr <;> linarith
    _ = _ := by ring

theorem series {a : ℕ → ℝ} (K : ℕ → ℕ) (h : ∀ n, |a n| ≤ limitA n) :
    ContDiff ℝ ∞ (fun x => ∑' n, a n * pulse n (K n) x) := by
  refine contDiff_tsum_of_eventually (v:=fun _ (n : ℕ) => 1/(n:ℝ)^2)
    (fun i => contDiff_const.mul (smooth_pulse _ _))
    (fun _ _ => (Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)) ?_
  intro r _
  obtain ⟨C,hc,b⟩ := derivative_constant r
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventual_bound r hc] with n hn
  intro x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul _
    (((smooth_pulse n (K n)).of_le (show (r:WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt),
    norm_mul,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  exact (mul_le_mul (h n) (b n (K n) x) (norm_nonneg _) ((abs_nonneg _).trans (h n))).trans hn
end
end Smooth
