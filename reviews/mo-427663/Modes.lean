import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.LinearCombination
namespace SeriesProblem
open Complex Matrix Finset
noncomputable section

def Solves (c : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ n, HasSum (fun m => c m n * a (m+n)) (a n)

def bin (m n : ℕ) : ℂ := (m+n).choose m
def mode (z : ℂ) (n : ℕ) := z^n / n.factorial

lemma eigen (z : ℂ) (n : ℕ) :
    HasSum (fun m => bin m n * mode z (m+n)) (exp z * mode z n) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.expSeries_div_hasSum_exp z).mul_right (mode z n)).congr_fun ?_
  intro m
  have h : bin m n * n.factorial * m.factorial = ((m+n).factorial : ℂ) := by
    unfold bin
    exact_mod_cast (show (m+n).choose m * n.factorial * m.factorial = (m+n).factorial by
      simpa only [Nat.add_comm n m] using Nat.add_choose_mul_factorial_mul_factorial n m)
  unfold mode
  rw [pow_add]
  have e (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [e]
  <;> linear_combination z^m*z^n*h

def freq (w : ℂ) (k : ℕ) := w + k * (2 * (Real.pi:ℂ) * I)

lemma periodic (w : ℂ) (k : ℕ) : exp (freq w k) = exp w := by
  rw [freq, exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]

lemma distinct (w : ℂ) (r : ℕ) :
    Function.Injective (fun i : Fin r => freq w i.val) := by
  have hp : (2 * (Real.pi:ℂ) * I) ≠ 0 := by
    have h : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) h) I_ne_zero
  intro i j e
  apply Fin.ext
  exact_mod_cast (mul_right_cancel₀ hp (add_left_cancel e) : (i.val:ℂ) = j.val)

end
end SeriesProblem
