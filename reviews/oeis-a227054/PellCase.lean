import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Nonsquare case adapted from avivorly, lefttosolve2/open-math-agents
proofs/oeis-a227054.lean (#37168), Apache 2.0. Standalone definitions and imports. -/
namespace Tri
def T (k : ℕ) := k*(k+1)/2
def IsZero (n : ℕ) := ¬ ∃ k j : ℕ, 1 ≤ k ∧ n * T k = T j
/-- Twice a triangular number. -/
lemma two_T (k : ℕ) : 2 * T k = k * (k + 1) := by
  show 2 * (k * (k + 1) / 2) = k * (k + 1)
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- The product form of `n * T k = T j`. -/
lemma T_eq_of (n k j : ℕ) (h : n * (k * (k + 1)) = j * (j + 1)) : n * T k = T j := by
  have h1 := two_T k
  have h2 := two_T j
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  calc 2 * (n * T k) = n * (2 * T k) := by ring
    _ = n * (k * (k + 1)) := by rw [h1]
    _ = j * (j + 1) := h
    _ = 2 * T j := h2.symm

/-- A witness shows that `a(n) ≠ 0`. -/
lemma not_zero_of (n k j : ℕ) (hk : 1 ≤ k) (h : n * T k = T j) : ¬ IsZero n := by
  intro hz
  exact hz ⟨k, j, hk, h⟩


lemma notzero_nonsq (n : ℕ) (hn : 1 ≤ n) (hsq : ¬ IsSquare (n : ℤ)) : ¬ IsZero n := by
  obtain ⟨x, y, hxy, hy0⟩ := Pell.exists_of_not_isSquare (by exact_mod_cast hn : (0 : ℤ) < n) hsq
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  have hy1 : 1 ≤ y ^ 2 := by linarith
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ |x| := abs_nonneg x
  have hb : 0 ≤ |y| := abs_nonneg y
  have hab : |x| ^ 2 - (n : ℤ) * |y| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hxy
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n * |y| ^ 2 + |x| * |y| :=
    ⟨(n * |y| ^ 2 + |x| * |y|).toNat, Int.toNat_of_nonneg (by positivity)⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = n * |y| ^ 2 + n * (|x| * |y|) :=
    ⟨(n * |y| ^ 2 + n * (|x| * |y|)).toNat, Int.toNat_of_nonneg (by positivity)⟩
  have hk1 : 1 ≤ k := by
    have e1 : (1 : ℤ) ≤ n * |y| ^ 2 := by
      rw [sq_abs]
      nlinarith
    have e2 : (0 : ℤ) ≤ |x| * |y| := mul_nonneg ha hb
    have e3 : (1 : ℤ) ≤ k := by rw [hk]; linarith
    exact_mod_cast e3
  have hZ : (n : ℤ) * ((k : ℤ) * ((k : ℤ) + 1)) = (j : ℤ) * ((j : ℤ) + 1) := by
    rw [hk, hj]
    linear_combination ((n : ℤ) - (n : ℤ) ^ 2) * |y| ^ 2 * hab
  have hN : n * (k * (k + 1)) = j * (j + 1) := by exact_mod_cast hZ
  exact not_zero_of n k j hk1 (T_eq_of n k j hN)


end Tri
