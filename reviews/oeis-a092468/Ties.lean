import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Ratio
open Filter Topology
noncomputable section

lemma central (j : ℕ) :
    ((j:ℝ)+1)*(j.centralBinom:ℝ)^2 ≤ (16:ℝ)^j := by
  induction j with
  | zero => norm_num [Nat.centralBinom]
  | succ j ih =>
    have h : ((j:ℝ)+1)*((j+1).centralBinom:ℝ) = 2*(2*j+1)*(j.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+1)^2 by positivity)
    rw [pow_succ (16:ℝ) j,mul_left_comm,← mul_pow,h]
    calc
      _ ≤ ((j:ℝ)+1)^2*(((j:ℝ)+1)*(j.centralBinom:ℝ)^2*16) := by
        have h' : 0 ≤ (12*(j:ℝ)+8)*(j.centralBinom:ℝ)^2 := by positivity
        linarith
      _ ≤ _ := by gcongr

def δ (n : ℕ) : ℝ := 1/Real.sqrt ((n:ℝ)/3+1)

lemma smallTie (n j : ℕ) (h : n ≤ 3*j) :
    ((2*j).choose j : ℝ) ≤ δ n*2^(2*j) := by
  have hp : 0 < Real.sqrt ((n:ℝ)/3+1) := by positivity
  rw [δ,one_div,inv_mul_eq_div]
  apply (le_div_iff₀ hp).mpr
  have k : (n:ℝ) ≤ 3*j := by exact_mod_cast h
  have b : (((2*j).choose j:ℝ)*Real.sqrt ((n:ℝ)/3+1))^2 ≤ ((2:ℝ)^(2*j))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_mul,← pow_mul, mul_comm j 2,pow_mul]
    calc
      _ ≤ ((j:ℝ)+1)*(j.centralBinom:ℝ)^2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := by convert central j using 1; norm_num
  nlinarith [show 0 < (2:ℝ)^(2*j) by positivity]

lemma limitTie : Tendsto δ atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)/3) (g:=fun n : ℕ => (n:ℝ)/3+1) (by intro n; simp) ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num : (0:ℝ)<3))
end
end Ratio
