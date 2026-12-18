import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Ratio
open Finset
noncomputable section

def term (m s : ℕ) : ℝ := (Nat.choose (m-2*s) s : ℝ)*2^s
def v (m : ℕ) := ∑ s ∈ range (m+1), term m s

lemma drop {m s : ℕ} (h : m < 3*s) : term m s = 0 := by
  rw [term,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

lemma extend {m b : ℕ} (h : m < 3*b) : v m = ∑ s ∈ range b, term m s := by
  by_cases e : b ≤ m+1
  · symm
    apply sum_subset (range_mono e)
    intro s _ hs
    simp only [mem_range] at hs
    exact drop (by omega)
  · apply sum_subset (range_mono (show m+1 ≤ b by omega))
    intro s _ hs
    simp only [mem_range] at hs
    exact drop (by omega)

lemma pascal (m s : ℕ) : term (m+3) (s+1) = term (m+2) (s+1) + 2*term m s := by
  by_cases h : m < 3*s
  · rw [drop (by omega),drop (by omega),drop h]; ring
  unfold term
  rw [show m+3-2*(s+1)=(m-2*s)+1 by omega, Nat.choose_succ_succ,
      show m+2-2*(s+1)=m-2*s by omega,pow_succ]
  push_cast
  ring

lemma relation (m : ℕ) : v (m+3) = v (m+2) + 2*v m := by
  rw [extend (b:=m+3) (by omega),extend (m:=m+2) (b:=m+3) (by omega),
      extend (m:=m) (b:=m+2) (by omega),sum_range_succ',sum_range_succ' (term (m+2))]
  simp only [pascal,sum_add_distrib,← mul_sum,show term (m+3) 0 = 1 by simp [term],
    show term (m+2) 0 = 1 by simp [term]]
  ring

lemma init : v 0 = 1 ∧ v 1 = 1 ∧ v 2 = 1 := by
  norm_num [v,sum_range_succ,term,Nat.choose]

lemma total (n : ℕ) : v (3*n) = ∑ s ∈ range (n+1), term (3*n) s :=
  extend (by omega)
end
end Ratio
