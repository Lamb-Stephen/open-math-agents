import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.IntervalCases
namespace Croft

abbrev good (m : ℕ) := ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m

def residue (i : ℕ) := [1,7,11,13,17,19,23,29].getD i 0
def pos (n : ℕ) := residue (n%8) + 30*(n/8)

theorem step (m : ℕ) : good (m+30) ↔ good m := by unfold good; omega

theorem count (m : ℕ) : Nat.count good (m+30) = Nat.count good m + 8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ+30 = m+30+1 by omega, Nat.count_succ, ih, Nat.count_succ]
    simp only [step]
    omega

theorem cell (i q : ℕ) (h : i < 8) :
    good (residue i + 30*q) ∧ Nat.count good (residue i + 30*q) = i + 8*q := by
  induction q with
  | zero => interval_cases i <;> decide
  | succ q ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,step,count,ih.2,Nat.mul_succ,← Nat.add_assoc]
    exact ⟨ih.1,rfl⟩

theorem indexed (n : ℕ) : Nat.nth good n = pos n := by
  obtain ⟨p,h⟩ := cell (n%8) (n/8) (by omega)
  rw [Nat.mod_add_div] at h
  exact (congrArg (Nat.nth good) h.symm).trans (Nat.nth_count p)

theorem shift (n : ℕ) : pos (n+32) = pos n + 120 := by
  unfold pos
  rw [show (n+32)%8 = n%8 by omega]
  omega

theorem pos_pos (n : ℕ) : 0 < pos n := by
  have g : good (pos n) := (cell (n%8) (n/8) (by omega)).1
  unfold good at g
  omega
end Croft
