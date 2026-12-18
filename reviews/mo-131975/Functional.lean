import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Smooth
open Finset
noncomputable section

def weight (n j : ℕ) : ℝ := (-1:ℝ)^(n-j)*n.choose j
def L (n : ℕ) (f : ℝ → ℝ) := ∑ j ∈ range (n+1), weight n j * f ((j:ℝ)/n)
lemma mag (n j : ℕ) : |weight n j| = n.choose j := by simp [weight,abs_mul,abs_pow]
lemma wne {n k : ℕ} (h : k≤n) : weight n k ≠ 0 :=
  abs_ne_zero.mp (by rw [mag];exact_mod_cast (Nat.choose_pos h).ne')

lemma growth {n j k : ℕ} (h : 4*k ≤ n) (u : j ≤ k) :
    2^(k-j)*n.choose j ≤ n.choose k := by
  induction k,u using Nat.le_induction with
  | base => simp
  | succ a le ih =>
    have e : n.choose a * 2 ≤ n.choose (a+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
      rw [Nat.choose_succ_right_eq,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show a+1-j=a-j+1 by omega,pow_succ,mul_right_comm]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans e

def early (n k : ℕ) (f : ℝ → ℝ) := ∀ j : ℕ, f ((j:ℝ)/n) ≠ 0 → j+n.sqrt ≤ k
def amp (n k : ℕ) (f : ℝ → ℝ) := -L n f / weight n k
def limitA (n : ℕ) : ℝ := 2*(n+1)/(2:ℝ)^n.sqrt

lemma small_amp {n k : ℕ} {f : ℝ → ℝ} (h : 4*k ≤ n)
    (hs : early n k f) (hf : ∀ x, |f x| ≤ 2) : |amp n k f| ≤ limitA n := by
  have p : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (show k≤n by omega)
  unfold amp limitA
  rw [abs_div,abs_neg,mag,div_le_iff₀ p]
  have b (j : ℕ) : |weight n j * f ((j:ℝ)/n)| ≤ 2/(2:ℝ)^n.sqrt * n.choose k := by
    by_cases z : f ((j:ℝ)/n) = 0
    · rw [z,mul_zero,abs_zero]; positivity
    have u := hs j z
    have r : (2:ℝ)^n.sqrt*n.choose j ≤ n.choose k := by
      exact_mod_cast (Nat.mul_le_mul_right (n.choose j)
        (Nat.pow_le_pow_right (by decide : 0<2) (show n.sqrt≤k-j by omega))).trans (growth h (by omega))
    rw [abs_mul,mag]
    refine (mul_le_mul_of_nonneg_left (hf _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => b j).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)
end
end Smooth
