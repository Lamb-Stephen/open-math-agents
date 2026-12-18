import Split
import Kernel
namespace Below
noncomputable section
open PowerSeries

def down (k i : ℕ) : PS := mk fun n => (A (n+i) n k : ℚ)
def up (k i : ℕ) : PS := mk fun n => (A n (n+i) k : ℚ)
def diag (k : ℕ) := up k 0

theorem lo (k i : ℕ) : down k (i+1) = down k i + X*down k (i+2) := by
  ext n
  cases n with
  | zero =>
    simp [down]
    rw [count _ _ _ (by omega)]
    simp
  | succ n =>
    simp only [down,map_add,coeff_succ_X_mul,coeff_mk]
    rw [count _ _ _ (by omega)]
    simp (disch := omega) only [if_neg, Nat.cast_add]
    rw [show n+1+(i+1)-1=n+1+i by omega,show n+1+(i+1)=n+(i+2) by omega]
    rfl

theorem hi0 (i : ℕ) : up 0 (i+1) = up 0 i := by
  ext n
  simp only [up,coeff_mk]
  rw [count _ _ _ (by omega)]
  simp (disch := omega) only [if_neg, if_pos, show n+(i+1)-1=n+i by omega]
  split_ifs <;> simp

theorem hi (k i : ℕ) : up (k+1) (i+1) = up (k+1) i + X*up k (i+2) := by
  ext n
  cases n with
  | zero =>
    simp [up]
    rw [count _ _ _ (by omega)]
    simp
  | succ n =>
    simp only [up,map_add,coeff_succ_X_mul,coeff_mk]
    rw [count _ _ _ (by omega)]
    simp (disch := omega) only [if_neg,if_pos, Nat.cast_add, Nat.add_sub_cancel,
      show n+1+(i+1)-1=n+1+i by omega]
    rw [show n+1+(i+1)=n+(i+2) by omega,add_comm]

theorem middle (k : ℕ) : diag k = (if k=0 then 1 else 0) + X*(down k 1 + up k 1) := by
  ext n
  cases n with
  | zero =>
    by_cases h : k=0 <;> simp [diag,up,zero,h]
  | succ n =>
    simp only [diag,up,down,map_add,coeff_succ_X_mul,coeff_mk,Nat.add_zero]
    rw [count _ _ _ (by omega)]
    split_ifs <;> first | contradiction | omega | simp [add_comm]
end
end Below
