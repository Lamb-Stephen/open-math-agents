import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
namespace Ratio
open Filter Topology
noncomputable section

lemma stability (u : ℕ → ℝ) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 0.42)
    (e : ∀ n, u (n+3) = (1-b)*u (n+2) + b*u n) (u0 : 0 < u 0)
    (u1 : 0 < u 1) (u2 : 0 < u 2) :
    ∃ c : ℝ, 0 < c ∧ Tendsto u atTop (𝓝 c) := by
  let d := fun n : ℕ => u (n+1)-u n
  let M := |d 0|+2*|d 1|
  have hm : 0 ≤ M := by unfold M; positivity
  have bound (n : ℕ) : |d n| ≤ M*0.95^n := by
    induction n using Nat.twoStepInduction with
    | zero => unfold M; norm_num
    | one => unfold M; norm_num; linarith [abs_nonneg (d 0),abs_nonneg (d 1)]
    | more n ih jh =>
      have eq : d (n+2) = -(b*(d (n+1)+d n)) := by
        unfold d
        linear_combination e n
      rw [eq,abs_neg,abs_mul,abs_of_pos hb]
      calc
        _ ≤ b*(M*0.95^(n+1)+M*0.95^n) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add jh ih)) hb.le
        _ ≤ 0.42*(M*0.95^(n+1)+M*0.95^n) :=
          mul_le_mul_of_nonneg_right hb' (by positivity)
        _ ≤ _ := by
          rw [pow_succ,pow_succ,pow_succ]
          linarith [show 0 ≤ M*0.95^n by positivity]
  have td : Tendsto d atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => M*(0.95:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.95)
        (by norm_num)).const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim
      (fun n => (abs_le.mp (bound n)).1) (fun n => (abs_le.mp (bound n)).2)
  let I := u 2 + b*(u 1+u 0)
  have same (n : ℕ) : u (n+2)+b*(u (n+1)+u n) = I := by
    induction n with
    | zero => rfl
    | succ n ih => linear_combination e n + ih
  have hp : 0 < 1+2*b := by positivity
  refine ⟨I/(1+2*b),by unfold I; positivity,?_⟩
  have td1 : Tendsto (fun n => d (n+1)) atTop (𝓝 0) :=
    td.comp (tendsto_add_atTop_nat 1)
  have lim := ((tendsto_const_nhds (x:=I)).sub
    (td1.add (td.const_mul (1+b)))).div_const (1+2*b)
  simp only [mul_zero,add_zero,sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  apply (div_eq_iff hp.ne').mpr
  unfold d
  linear_combination -(same n)
end
end Ratio
