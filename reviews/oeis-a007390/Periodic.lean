import Inputs
import Mathlib.Algebra.Group.Fin.Basic

namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

def idx (n : ℕ) [NeZero n] (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩
def bit (x : Bits n) (i : ℕ) := x (idx n i)
def window (x : Bits n) (i : ℕ) : State := (bit x i,bit x (i+1),bit x (i+2),bit x (i+3))
def feed (x : Bits n) (i m : ℕ) : Bits m := fun j => bit x (i+j.val+4)

theorem periodic (x : Bits n) (i : ℕ) : bit x (n+i) = bit x i := by simp [bit,idx]

theorem wraps (x : Bits n) : window x n = window x 0 := by
  simp [window,periodic,show bit x n = bit x 0 from by simpa using periodic x 0]

theorem slide (x : Bits n) (i : ℕ) : shift (window x i) (bit x (i+4)) = window x (i+1) := rfl

theorem tail (x : Bits n) (i m : ℕ) : Fin.tail (feed x i (m+1)) = feed x (i+1) m := by
  funext j
  change bit x (i+(j.val+1)+4) = bit x (i+1+j.val+4)
  rw [show i+(j.val+1)=i+1+j.val by omega]

theorem lands (x : Bits n) (i m : ℕ) : finish m (window x i) (feed x i m) = window x (i+m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [finish,tail,show feed x i (m+1) 0 = bit x (i+4) from rfl,slide,ih,
      show i+1+m=i+(m+1) by omega]

def localOK (k : Kind) (x : Bits n) (i : ℕ) := legal k (window x i) (bit x (i+4)) = true

theorem valid (k : Kind) (x : Bits n) (m i r : ℕ) :
    passes k m r (window x i) (feed x i m) ↔
    (∀ j < m, localOK k x (i+j)) ∧ (∑ j ∈ range m, price k (window x (i+j))) ≤ r := by
  induction m generalizing i r with
  | zero => simp [passes]
  | succ m ih =>
    rw [passes,tail,show feed x i (m+1) 0 = bit x (i+4) from rfl,slide,ih,sum_range_succ']
    have e : ∀ j, i+(j+1)=i+1+j := by intro j; omega
    conv_lhs => simp only [Nat.add_zero]
    conv_rhs => rhs; lhs; lhs; arg 2; ext j; rw [e]
    simp only [Nat.add_zero]
    change (localOK k x i ∧ _ ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨a,b,c,d⟩
      refine ⟨?_,by omega⟩
      rintro (_|j) h
      · exact a
      · rw [e]; exact c j (by omega)
    · rintro ⟨u,v⟩
      refine ⟨u 0 (by omega),by omega,?_,by omega⟩
      intro j h
      rw [← e]; exact u _ (by omega)

theorem move_index (i : Fin n) : idx n (i.val+4) = i + 4 := by
  apply Fin.ext
  rw [Fin.val_add]
  change (i.val+4)%n = (i.val+(4%n))%n
  simp

def rotate (n : ℕ) [NeZero n] : Bits n ≃ Bits n where
  toFun x := feed x 0 n
  invFun y i := y (i-4)
  left_inv x := by funext i; simp [feed,bit,move_index]
  right_inv y := by funext i; simp [feed,bit,move_index]

end Cycle
