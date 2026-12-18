import Periodic
namespace Cycle
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} [NeZero n]

def accepts (k : Kind) (x : Bits n) :=
  (∀ i < n, localOK k x i) ∧ (∑ i ∈ range n, price k (window x i)) ≤ 1

def family (k : Kind) (n : ℕ) [NeZero n] := univ.filter (accepts (n:=n) k)

theorem single (k : Kind) (x : Bits n) (hn : 4 ≤ n) :
    ∑ s : State, takeWord k s n 1 s (feed x 0 n) = if accepts k x then 1 else 0 := by
  have h (s : State) : finish n s (feed x 0 n) = window x 0 := by
    rw [forget n hn s (window x 0),lands,Nat.zero_add,wraps]
  rw [sum_eq_single (window x 0)]
  · simp [takeWord,h,valid,accepts]
    congr 1 <;> first | exact Subsingleton.elim _ _ | rfl
  · intro s _ hs
    simp [takeWord,h,Ne.symm hs]
  · simp

theorem enumerated (k : Kind) (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    total k n = (family k n).card := by
  unfold total
  simp_rw [count_paths]
  rw [sum_comm,← (rotate n).sum_comp]
  change ∑ x : Bits n, ∑ s : State, takeWord k s n 1 s (feed x 0 n) = _
  simp_rw [fun x => single k x hn]
  simp [← sum_filter,family]
end
end Cycle
