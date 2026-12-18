import Scan
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Cycle
open Kind Finset

theorem advance (k : Kind) (t : State) (n r : ℕ) (s : State) :
    paths k t (n+1) r s =
    (if legal k s false && price k s ≤ r then paths k t n (r-price k s) (shift s false) else 0) +
    (if legal k s true && price k s ≤ r then paths k t n (r-price k s) (shift s true) else 0) := rfl

theorem run_plain (n r : ℕ) (s t : State) (h : r ≤ 1) :
    paths plain t (n+5) r s = paths plain t (n+4) r s + paths plain t (n+3) r s := by
  induction n generalizing r s with
  | zero => exact eq_of_beq (tested check_plain r h s t)
  | succ n ih =>
    have u := ih (r-price plain s) (shift s false) (by omega)
    have v := ih (r-price plain s) (shift s true) (by omega)
    rw [show n.succ+5=n+5+1 by omega,advance plain t (n+5) r s,
      show n.succ+4=n+4+1 by omega,advance plain t (n+4) r s,
      show n.succ+3=n+3+1 by omega,advance plain t (n+3) r s]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    split_ifs <;> omega

theorem rec_plain (n : ℕ) :
    total plain (n+5) = total plain (n+4) + total plain (n+3) := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => run_plain n 1 s s le_rfl

theorem run_third (n r : ℕ) (s t : State) (h : r ≤ 1) :
    paths third t (n+8) r s = paths third t (n+6) r s + paths third t (n+3) r s := by
  induction n generalizing r s with
  | zero => exact eq_of_beq (tested check_third r h s t)
  | succ n ih =>
    have u := ih (r-price third s) (shift s false) (by omega)
    have v := ih (r-price third s) (shift s true) (by omega)
    rw [show n.succ+8=n+8+1 by omega,advance third t (n+8) r s,
      show n.succ+6=n+6+1 by omega,advance third t (n+6) r s,
      show n.succ+3=n+3+1 by omega,advance third t (n+3) r s]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    split_ifs <;> omega

theorem rec_third (n : ℕ) :
    total third (n+8) = total third (n+6) + total third (n+3) := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => run_third n 1 s s le_rfl

theorem run_tight (n r : ℕ) (s t : State) (h : r ≤ 1) :
    paths tight t (n+7) r s + paths tight t (n+3) r s = 2*paths tight t (n+5) r s := by
  induction n generalizing r s with
  | zero => exact eq_of_beq (tested check_tight r h s t)
  | succ n ih =>
    have u := ih (r-price tight s) (shift s false) (by omega)
    have v := ih (r-price tight s) (shift s true) (by omega)
    rw [show n.succ+7=n+7+1 by omega,advance tight t (n+7) r s,
      show n.succ+5=n+5+1 by omega,advance tight t (n+5) r s,
      show n.succ+3=n+3+1 by omega,advance tight t (n+3) r s]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    split_ifs <;> omega

theorem rec_tight (n : ℕ) :
    total tight (n+7) + total tight (n+3) = 2*total tight (n+5) := by
  unfold total
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun s _ => run_tight n 1 s s le_rfl

end Cycle
