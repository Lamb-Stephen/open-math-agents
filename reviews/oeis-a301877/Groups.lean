import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Cows
open Finset

def N : ℕ → ℕ
  | 0 | 1 | 2 => 1
  | n+3 => N (n+2) + N n

def size : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => N n

def before (n : ℕ) := ∑ k ∈ range n, size k
def groupSum (b m : ℕ) : ℤ := ∑ j ∈ range m, ((b : ℤ) + j + 1)
def a (n : ℕ) := groupSum (before n) (size n)

theorem blocks (n : ℕ) : before (n+2) = N (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change before (n+2+1) = N (n+3)
    unfold before at *
    rw [sum_range_succ,ih,size,N.eq_4]

theorem twice (b m : ℕ) : 2 * groupSum b m = (2*(b : ℤ)+m+1)*m := by
  induction m with
  | zero => simp [groupSum]
  | succ m ih =>
    unfold groupSum at *
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem formula (n : ℕ) : 2 * a (n+2) = (2*(N (n+2) : ℤ)+N n+1)*N n := by
  rw [a,twice,blocks,size]
end Cows
