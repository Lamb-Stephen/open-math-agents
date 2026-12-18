import Mentor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Mentor
open Finset

def schedule (j : ℕ) : Bool := decide (Nat.log 16 j % 2 = 0)

lemma chunk (r j : ℕ) (l : 16^r ≤ j) (u : j < 16*16^r) :
    schedule j = decide (r%2 = 0) := by
  have h : j < 16^(r+1) := by rw [pow_succ'];exact u
  rw [schedule,Nat.log_eq_of_pow_le_of_lt_pow l h]

lemma fast (r : ℕ) (e : r%2 = 0) (t : ℕ) (ht : t ≤ 32*16^r) :
    t ≤ depth schedule t + 16^r := by
  have a (j : ℕ) (hj : j ≤ 16*16^r) : j ≤ extra schedule j + 16^r := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases g : 16^r ≤ j
      · have f := chunk r j g (by omega)
        have := ih (by omega)
        unfold extra at *
        rw [sum_range_succ,f]
        simp [e]
        omega
      omega
  have := a (t/2) (by omega)
  unfold depth
  omega

lemma slow (r : ℕ) (e : r%2 ≠ 0) (t : ℕ) (ht : t ≤ 32*16^r) :
    2*depth schedule t ≤ t+1+2*16^r := by
  have a (j : ℕ) (hj : j ≤ 16*16^r) : extra schedule j ≤ 16^r := by
    induction j with
    | zero => simp [extra]
    | succ j ih =>
      by_cases g : 16^r ≤ j
      · have f := chunk r j g (by omega)
        have b := ih (by omega)
        unfold extra at *
        rw [sum_range_succ,f]
        simpa [e] using b
      have h := (bounds schedule (2*(j+1))).2
      unfold depth at h
      rw [show 2*(j+1)/2 = j+1 by omega] at h
      omega
  have := a (t/2) (by omega)
  unfold depth
  omega
end Mentor
