import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace Cube
open Finset

def cost (m k : ℕ) := min k (m+1-k)

theorem splice (m : ℕ) (f g : ℕ → ℕ) (hf : f (m+1) = 0) (hg : g 0 = 0) :
    (∑ k ∈ range (m+1), (f k + g (k+1))) =
    ∑ k ∈ range (m+2), (f k + g k) := by
  rw [sum_add_distrib,sum_add_distrib,sum_range_succ f (m+1),sum_range_succ' g (m+1),hf,hg]
  simp

def lower (m k : ℕ) := if k ≤ m/2 then (m+1).choose k * k else 0
def upper (m k : ℕ) := if m/2 < k then (m+1).choose k * (m+1-k) else 0

theorem parts (m k : ℕ) :
    upper m k + lower m k = (m+1).choose k * cost m k := by
  unfold upper lower cost
  split_ifs <;> first | omega | simp [min_eq_left (show k ≤ m+1-k by omega)] |
    simp [min_eq_right (show m+1-k ≤ k by omega)]

theorem cancel_mid (m k : ℕ) :
    upper m k + lower m (k+1) + (if k = m/2 then (m+1)*m.choose k else 0) =
    (m+1)*m.choose k := by
  unfold upper lower
  rw [← Nat.add_one_mul_choose_eq,← Nat.choose_mul_succ_eq,mul_comm (m.choose k)]
  split_ifs <;> omega

theorem full (m : ℕ) :
    (∑ k ∈ range (m+2), (m+1).choose k * cost m k) + (m+1)*m.choose (m/2) =
    (m+1)*2^m := by
  simp_rw [← parts]
  rw [← splice m (upper m) (lower m) (by simp [upper]) (by simp [lower])]
  have t := sum_congr (s₁ := range (m+1)) rfl (fun k _ => cancel_mid m k)
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega)),← mul_sum,
    Nat.sum_range_choose] at t
  exact t

theorem pascal (m : ℕ) :
    (∑ k ∈ range (m+1), m.choose k * (cost m k + cost m (k+1))) =
    ∑ k ∈ range (m+2), (m+1).choose k * cost m k := by
  let f := fun k => m.choose k * cost m k
  let g := fun k => m.choose (k-1) * cost m k
  have h : ∀ k, m.choose k * (cost m k + cost m (k+1)) = f k + g (k+1) := by
    intro k; simp [f,g,mul_add]
  simp_rw [h]
  rw [splice m f g (by simp [f,cost]) (by simp [g,cost])]
  apply sum_congr rfl
  intro k _
  cases k with
  | zero => simp [f,g,cost]
  | succ k => simp [f,g,Nat.choose_succ_succ,add_mul,add_comm]

end Cube
