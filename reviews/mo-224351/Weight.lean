import Triangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
namespace Simsun
open Nat Real Finset
def w : ℕ → ℕ
| 0 => 1
| n+1 => (2*n+1) * w n

lemma formula (m : ℕ) : (2*m).factorial = w m * (2^m * m.factorial) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,factorial_succ,factorial_succ,ih,w,
      factorial_succ,pow_succ]
    ring

def A (p : ℕ) : ℕ := ∑ k ∈ range (p+1), c (2*p) k *
    ((2*(p-k)).factorial / (2^(p-k) * (p-k).factorial))

lemma rewriteA (p : ℕ) : A p = ∑ k ∈ range (p+1), c (2*p) k * w (p-k) := by
  apply sum_congr rfl
  intro k _
  rw [formula,Nat.mul_div_cancel _ (by positivity)]

lemma whi {m p : ℕ} (h : m≤p) : w m ≤ (2*p)^m := by
  induction m with
  | zero => simp [w]
  | succ m ih =>
    rw [w,Nat.pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

lemma wlo (m : ℕ) : (m:ℝ)^m ≤ exp 1 ^ m * (w m : ℝ) := by
  have h : m.factorial ≤ w m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [w,factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have u := (div_le_iff₀ (by positivity : (0:ℝ)<m.factorial)).mp
    (Real.pow_div_factorial_le_exp m (by positivity : (0:ℝ)≤m) m)
  rw [← Real.exp_nat_mul, mul_one]
  exact u.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (exp_pos _).le)
end Simsun
