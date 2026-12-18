import Mathlib.Tactic.Ring
import Blocks
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Mentor
open Finset

def mass (b : ℕ → Bool) (T : ℕ) := ∑ j ∈ range T, depth b (j+1)
def count (b : ℕ → Bool) (T k : ℕ) :=
  ((range T).filter fun j => depth b (j+1) = k).card

lemma triangular (T : ℕ) : 2*(∑ j ∈ range T, (j+1)) = T*(T+1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

lemma growth (b : ℕ → Bool) (T : ℕ) :
    T*(T+1) ≤ 4*mass b T ∧ 2*mass b T ≤ T*(T+1) := by
  have h := sum_le_sum (s := range T) (fun i _ => (bounds b (i+1)).1)
  rw [← mul_sum] at h
  have a := sum_le_sum (s := range T) (fun i _ => (bounds b (i+1)).2)
  unfold mass
  constructor <;> linarith [triangular T]

def time (r : ℕ) := 32*16^r

lemma high (r : ℕ) (e : r%2 = 0) : 15*(time r)^2 ≤ 32*mass schedule (time r) := by
  have h := sum_le_sum (s := range (time r))
    (fun i hi => fast r e (i+1) (mem_range.mp hi))
  have t := triangular (time r)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at h t
  unfold mass time at *
  nlinarith [Nat.zero_le (16^r)]

lemma low (r : ℕ) (e : r%2 ≠ 0) : 16*mass schedule (time r) ≤ 5*(time r)^2 := by
  have h := sum_le_sum (s := range (time r))
    (fun i hi => slow r e (i+1) (mem_range.mp hi))
  rw [← mul_sum] at h
  have t := triangular (time r)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at h t
  have a : 0 < 16^r := by positivity
  unfold mass time at *
  nlinarith [Nat.mul_le_mul_left (16^r) (show 1 ≤ 16^r by omega)]

end Mentor
