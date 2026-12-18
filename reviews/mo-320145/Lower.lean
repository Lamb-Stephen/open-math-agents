import Divide
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
namespace Narrow
open Polynomial

lemma gap (x : ℕ → ℤ) (h : StrictMono x) (i n : ℕ) :
    (n:ℚ)+1 ≤ (x (i+n+1):ℚ) - x i := by
  have a : (n:ℤ)+1 ≤ x (i+n+1) - x i := by
    induction n with
    | zero =>
      have := h (show i < i+0+1 by omega)
      omega
    | succ n ih =>
      have := h (show i+n+1 < i+(n+1)+1 by omega)
      omega
  exact_mod_cast a

lemma bound (x : ℕ → ℤ) (h : StrictMono x) (f : ℤ → ℚ) (d : ℚ) (n i : ℕ)
    (hf : ∀ j, i ≤ j → j ≤ i+n+1 → 0 ≤ f (x j) ∧ f (x j) ≤ d) :
    ((n+1).factorial:ℚ) * |dd x f (n+1) i| ≤ 2^n * d := by
  have g := gap x h i n
  have t : 0 < (x (i+n+1):ℚ) - x i := lt_of_lt_of_le (by positivity) g
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,dd,abs_div,abs_of_pos t]
  have a : ((n:ℚ)+1)*n.factorial *
      (|dd x f n (i+1) - dd x f n i| / ((x (i+n+1):ℚ) - x i)) ≤
      n.factorial * |dd x f n (i+1) - dd x f n i| := by
    rw [← mul_div_assoc,div_le_iff₀ t]
    linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ (n.factorial:ℚ) *
      |dd x f n (i+1) - dd x f n i| by positivity)]
  apply a.trans
  clear a g t
  cases n with
  | zero =>
    simp only [Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,dd]
    rw [abs_le]
    constructor <;> linarith [hf i le_rfl (by omega), hf (i+1) (by omega) (by omega)]
  | succ n =>
    have u := bound x h f d n i (fun j hj b => hf j hj (by omega))
    have v := bound x h f d n (i+1) (fun j hj b => hf j (by omega) (by omega))
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : (0:ℚ) ≤ (n+1).factorial)).trans
    rw [pow_succ]
    linarith
termination_by n
end Narrow
