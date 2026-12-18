import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Rows
open Finset
def seed : ℕ → ℚ
| 0 | 1 | 3 | 4 => 1
| 2 => 2
| _ => 0

/-- Row n+2 counted from its right endpoint, with zero padding. -/
def r : ℕ → ℕ → ℚ
| 0, d => seed d
| n+1, 0 => r n 0 + r n 1
| n+1, d+1 => r n d + r n (d+1) + r n (d+2)

lemma beyond (n d : ℕ) (h : n+4 < d) : r n d = 0 := by
  induction n generalizing d with
  | zero =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ d by omega)
    rfl
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d => rw [r,ih _ (by omega),ih _ (by omega),ih _ (by omega)]; ring

lemma ends (n : ℕ) : r n (n+4) = 1 ∧ r n (n+3) = (n:ℚ)+1 := by
  induction n with
  | zero => norm_num [r,seed]
  | succ n ih =>
    constructor
    · rw [show n+1+4=n+4+1 by omega,r,ih.1,beyond _ _ (by omega),beyond _ _ (by omega)]
      ring
    · rw [show n+1+3=n+3+1 by omega,r,ih.2,ih.1,beyond _ _ (by omega)]
      push_cast
      ring

def T : ℕ → ℕ → ℚ
| 0, k => if k=0 then 1 else 0
| 1, k => if k≤1 then 1 else 0
| n+2,k => if k ≤ n+4 then r n (n+4-k) else 0

lemma left (n : ℕ) : T (n+2) 0 = 1 ∧ T (n+2) 1 = (n:ℚ)+1 := by
  simp [T,ends]

lemma middle (n k : ℕ) (h : 2 ≤ k) (u : k ≤ n+4) :
    T (n+3) k = T (n+2) (k-2) + T (n+2) (k-1) + T (n+2) k := by
  simp only [T,if_pos (show k ≤ n+1+4 by omega), if_pos u,
    if_pos (show k-2 ≤ n+4 by omega), if_pos (show k-1 ≤ n+4 by omega)]
  rw [show n+1+4-k=n+4-k+1 by omega, r,
      show n+4-(k-2)=n+4-k+2 by omega, show n+4-(k-1)=n+4-k+1 by omega]
  ring

lemma right (n : ℕ) : T (n+3) (n+5) = T (n+2) (n+3) + T (n+2) (n+4) := by
  simp [T,r,add_comm]

def a (n : ℕ) := ∑ i ∈ range n, T (i+1) i
lemma diff (n : ℕ) : a (n+2) = a (n+1) + r n 3 := by
  rw [a,sum_range_succ,a]
  simp [T]
end Rows
