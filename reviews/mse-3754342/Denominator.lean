import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Decimal
open Filter Topology
noncomputable section

def digit (x : ℝ) (n : ℕ) : ℤ := ⌊x*10^n⌋ % 10

def den (a b : ℕ) : ℕ → ℝ
| 0 => b
| n+1 => den a b n + (digit (a / den a b n) (n+1) : ℝ)/10^(n+1)

lemma nines (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 8) (n : ℕ) :
    digit ((8:ℝ)*m/(9*m-1/10^n)) (n+1) = 9 := by
  have rep (i : ℕ) : ∃ w : ℤ, (8:ℝ)*10^i = 9*w+8 := by
    induction i with
    | zero => exact ⟨0,by norm_num⟩
    | succ i ih =>
      obtain ⟨w,h⟩ := ih
      refine ⟨10*w+8,?_⟩
      push_cast
      rw [pow_succ]
      linear_combination 10*h
  obtain ⟨w,hw⟩ := rep n
  have t : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
  have p : 0 < (10:ℝ)^n := by positivity
  have l : (2:ℝ) ≤ m := by exact_mod_cast lo
  have u : (m:ℝ) ≤ 8 := by exact_mod_cast hi
  have f : (1:ℝ)/10^n ≤ 1 := by rw [div_le_iff₀ p];linarith
  have q : (0:ℝ) < 9*m - 1/10^n := by linarith
  have e : (8:ℝ)*m/(9*m-1/10^n)*10^(n+1) =
      10*w+80/9+80/(9*(9*m-1/10^n)) := by
    rw [pow_succ]
    have hd : (9*(m:ℝ)-1/10^n)*10^n=9*m*10^n-1 := by field_simp
    generalize (9*(m:ℝ)-1/10^n) = D at hd q ⊢
    field_simp
    linear_combination (10*D)*hw - 80*hd
  have lb : (1:ℝ)/9 ≤ 80/(9*(9*m-1/10^n)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show 0 < (1:ℝ)/10^n by positivity]
  have ub : (80:ℝ)/(9*(9*m-1/10^n)) < 10/9 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have fl : ⌊(8:ℝ)*m/(9*m-1/10^n)*10^(n+1)⌋ = 10*w+9 := by
    rw [Int.floor_eq_iff,e]
    push_cast
    constructor <;> linarith
  unfold digit
  rw [fl]
  omega

theorem formula (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 8) (n : ℕ) :
    den (8*m) (9*m-1) n = 9*(m:ℝ)-1/10^n := by
  induction n with
  | zero => rw [den,Nat.cast_sub (by omega)];push_cast;ring
  | succ n ih =>
    rw [den,ih]
    push_cast
    rw [nines m lo hi n,pow_succ]
    push_cast
    field_simp
    ring

theorem denominator (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 8) :
    Tendsto (fun n => ((8*m:ℕ):ℝ)/den (8*m) (9*m-1) n) atTop (𝓝 (8/9:ℝ)) := by
  have mp : (0:ℝ) < m := by positivity
  have h : Tendsto (fun n : ℕ => (1:ℝ)/10^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have e := (tendsto_const_nhds (x:=(8:ℝ)*m)).div
    ((tendsto_const_nhds (x:=(9:ℝ)*m)).sub h) (by rw [sub_zero];positivity)
  rw [sub_zero,show (8:ℝ)*m/(9*m) = 8/9 by field_simp] at e
  simp only [formula m lo hi,Nat.cast_mul,Nat.cast_ofNat]
  exact e
end
end Decimal
