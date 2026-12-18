import Bounds
import Whole
import Mathlib.Analysis.SpecificLimits.Normed
namespace Ratio
open Filter Topology
noncomputable section
lemma limitTail :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(1/ρ)^n/L^n) atTop (𝓝 0) := by
  let r := 1/ρ/L
  have p := rho
  have q : 0 < L := by linarith [large.1]
  have rp : 0 < r := by unfold r; positivity
  have rs : r < 1 := by
    unfold r
    rw [div_lt_iff₀ q,one_mul,div_lt_iff₀ p,mul_comm L]
    exact large.2
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one 2 rp.le rs).comp
    (tendsto_add_atTop_nat 1)
  have t' := t.div_const r
  rw [zero_div] at t'
  apply t'.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ r n]
  rw [← mul_assoc,mul_div_cancel_right₀ _ rp.ne',show r=1/ρ/L by rfl,div_pow,mul_div_assoc]

theorem growth : ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => A n/L^n) atTop (𝓝 c) := by
  obtain ⟨c,hc,h⟩ := whole
  have ht := h.sub limitTail
  have hu := h.add (limitTie.mul h)
  rw [sub_zero] at ht
  rw [zero_mul,add_zero] at hu
  have lp : 0 < L := by linarith [large.1]
  refine ⟨c/2,by positivity,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (ht.div_const 2) (hu.div_const 2)
  · intro n
    dsimp
    rw [← sub_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith [lo n]) (by positivity)
  · intro n
    dsimp
    rw [← mul_div_assoc,← add_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith [hi n]) (by positivity)
end
end Ratio
