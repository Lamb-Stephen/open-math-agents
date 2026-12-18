import Words
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
namespace Ratio
open Finset
noncomputable section

def weight (n s j : ℕ) : ℝ :=
  ((3*n-2*s).choose s:ℝ)*(s.choose j:ℝ)

lemma bin (m i : ℕ) (hi : i ≤ m) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^i*y^(m-i)*(m.choose i:ℝ) ≤ (x+y)^m := by
  rw [add_pow]
  exact single_le_sum (f:=fun i => x^i*y^(m-i)*(m.choose i:ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (by omega))

def ρ : ℝ := 0.20515
lemma rho : 0 < ρ := by norm_num [ρ]

lemma tilt (j k : ℕ) (h : j ≤ k) :
    ρ^(j+k) ≤ (0.1987:ℝ)^j*0.59615^(3*k) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j+(j+d)=2*j+d by omega,pow_add,pow_mul,pow_mul (0.59615:ℝ),
    pow_add,← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num [ρ]) _)
    (pow_le_pow_left₀ rho.le (by norm_num [ρ]) _) (pow_nonneg rho.le _) (by positivity)

lemma tail (n s j : ℕ) (hs : s ≤ n) (hj : j ≤ s) (h : j ≤ n-s) :
    weight n s j ≤ (1/ρ)^n := by
  have hp := rho
  have e : ρ^n ≤ (0.1987:ℝ)^j*ρ^(s-j)*0.59615^(3*n-2*s-s) := by
    rw [show 3*n-2*s-s=3*(n-s) by omega,mul_right_comm]
    calc
      _ = ρ^(j+(n-s))*ρ^(s-j) := by rw [← pow_add,show j+(n-s)+(s-j)=n by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right (tilt j (n-s) h) (by positivity)
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right e (show 0 ≤ weight n s j by unfold weight; positivity)
    _ = ((0.1987:ℝ)^j*ρ^(s-j)*(s.choose j:ℝ))*0.59615^(3*n-2*s-s)*
        ((3*n-2*s).choose s:ℝ) := by unfold weight;ring
    _ ≤ (0.1987+ρ)^s*0.59615^(3*n-2*s-s)*((3*n-2*s).choose s:ℝ) := by
      gcongr
      exact bin s j hj _ _ (by norm_num) hp.le
    _ ≤ _ := by
      have b := bin (3*n-2*s) s (by omega) (0.1987+ρ) 0.59615 (by positivity) (by norm_num)
      rw [show 0.1987+ρ+0.59615=1 by norm_num [ρ],one_pow] at b
      exact b
end
end Ratio
