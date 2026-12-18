import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Smooth
open Finset
noncomputable section

open Filter
lemma dom (r : ℕ) (C : ℝ) (hp : 0<C) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)^r ≤ 2^n.sqrt := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (2*r)
    (by norm_num : (1:ℝ)<2)).bound (show 0 < 1/(C*4^r) by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((m+1)^2)] with n hn
  have z := Nat.le_sqrt'.mpr hn
  have a := hm n.sqrt (by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at a
  have q : (n:ℝ)+1 ≤ ((n.sqrt:ℝ)+1)^2 := by
    exact_mod_cast (show n+1 ≤ (n.sqrt+1)^2 from Nat.lt_succ_sqrt' n)
  have v : (1:ℝ) ≤ n.sqrt := by exact_mod_cast (show 1≤n.sqrt by omega)
  have w : (n:ℝ)+1 ≤ 4*(n.sqrt:ℝ)^2 := by nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w r) hp.le) ?_
  rw [mul_pow,← pow_mul]
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at a
  linarith
end
end Smooth
