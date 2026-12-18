import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Split
open Nat

lemma increasing (a b : ℕ) (h : a ≤ b) :
    centralBinom (a+1)*centralBinom b ≤ centralBinom a*centralBinom (b+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (a+1)*(b+1) by positivity)
  calc
    _ = ((a+1)*centralBinom (a+1))*((b+1)*centralBinom b) := by ring
    _ = (2*(2*a+1)*(b+1))*(centralBinom a*centralBinom b) := by
      rw [succ_mul_centralBinom_succ];ring
    _ ≤ (2*(2*b+1)*(a+1))*(centralBinom a*centralBinom b) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    _ = ((a+1)*centralBinom a)*((b+1)*centralBinom (b+1)) := by
      rw [succ_mul_centralBinom_succ];ring
    _ = _ := by ring

lemma ends (a b : ℕ) :
    centralBinom (a+1)*centralBinom (b+1) ≤ 2*centralBinom (a+b+1) := by
  induction a with
  | zero => simp [show centralBinom 1=2 by decide]
  | succ a ih =>
    let t := a+b+1
    have h := increasing (a+1) t (by unfold t;omega)
    rw [show a.succ+b+1=t+1 by unfold t;omega]
    apply Nat.le_of_mul_le_mul_right _ (centralBinom_pos t)
    calc
      _ = centralBinom (a+1+1)*centralBinom t*centralBinom (b+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = centralBinom (a+1)*centralBinom (b+1)*centralBinom (t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by unfold t;ring

lemma double_odd (b : ℕ) : 2*(2*b+1).choose b = centralBinom (b+1) := by
  change _ = (2*(b+1)).choose (b+1)
  rw [show 2*(b+1) = 2*b+1+1 by omega,choose_succ_succ',
    show (2*b+1).choose (b+1) = (2*b+1).choose b by
      rw [← choose_symm (show b≤2*b+1 by omega),show 2*b+1-b=b+1 by omega],two_mul]
end Split
