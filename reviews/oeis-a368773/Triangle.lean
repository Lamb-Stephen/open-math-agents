import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Anti
open Finset

def T (n k : ℕ) : ℚ :=
  if n < k then 0 else if n = 0 then 1 else
    (∑ j ∈ (range k).attach, T n j.val) + ∑ i ∈ (range n).attach, T i.val k
termination_by n+k
decreasing_by all_goals first | have := mem_range.mp j.property; omega | have := mem_range.mp i.property; omega

lemma outside {n k : ℕ} (h : n < k) : T n k = 0 := by rw [T, if_pos h]

lemma origin : T 0 0 = 1 := by rw [T]; simp

lemma recur {n k : ℕ} (h : k ≤ n) (p : 0 < n) :
    T n k = (∑ j ∈ range k, T n j) + ∑ i ∈ range n, T i k := by
  rw [T, if_neg (by omega), if_neg (by omega)]
  rw [sum_attach (range k) (T n), sum_attach (range n) (fun i => T i k)]

lemma first (n : ℕ) : T (n+2) 0 = 2*T (n+1) 0 := by
  have e := recur (n:=n+2) (k:=0) (by omega) (by omega)
  rw [sum_range_succ (fun i => T i 0) (n+1)] at e
  have f := recur (n:=n+1) (k:=0) (by omega) (by omega)
  simp at e f
  linarith

lemma one : T 1 0 = 1 := by
  simpa [origin] using recur (n:=1) (k:=0) (by decide) (by decide)

lemma border (k : ℕ) : T (k+1) (k+1) = 2*T (k+1) k - T k k := by
  have e := recur (n:=k+1) (k:=k+1) le_rfl (by omega)
  have f := recur (n:=k+1) (k:=k) (by omega) (by omega)
  rw [sum_range_succ, sum_eq_zero (s:=range (k+1)) (f:=fun i => T i (k+1))
    (fun i hi => outside (mem_range.mp hi))] at e
  rw [sum_range_succ (fun i => T i k) k, sum_eq_zero (s:=range k)
    (f:=fun i => T i k) (fun i hi => outside (mem_range.mp hi))] at f
  linarith

lemma localStep {n k : ℕ} (h : k < n) :
    T (n+1) (k+1) = 2*T n (k+1) + 2*T (n+1) k - 3*T n k := by
  have e := recur (n:=n+1) (k:=k+1) (by omega) (by omega)
  have f := recur (n:=n+1) (k:=k) (by omega) (by omega)
  have g := recur (n:=n) (k:=k+1) (by omega) (by omega)
  have i := recur (n:=n) (k:=k) (by omega) (by omega)
  rw [sum_range_succ, sum_range_succ (fun i => T i (k+1)) n] at e
  rw [sum_range_succ (fun i => T i k) n] at f
  rw [sum_range_succ (fun j => T n j) k] at g
  linarith
end Anti
