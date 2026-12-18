import Machine
open Finset
namespace Cycle

def finish : (m : ℕ) → State → Bits m → State
  | 0,s,_ => s
  | m+1,s,x => finish m (shift s (x 0)) (Fin.tail x)

def passes (k : Kind) : (m : ℕ) → ℕ → State → Bits m → Prop
  | 0,_,_,_ => True
  | m+1,r,s,x => legal k s (x 0) ∧ price k s ≤ r ∧
      passes k m (r-price k s) (shift s (x 0)) (Fin.tail x)

theorem forget (m : ℕ) (h : 4 ≤ m) (s t : State) (x : Bits m) :
    finish m s x = finish m t x := by
  obtain ⟨j,rfl⟩ : ∃ j, m = j+4 := ⟨m-4,by omega⟩
  rfl

noncomputable section
open scoped Classical

def takeWord (k : Kind) (t : State) (m r : ℕ) (s : State) (x : Bits m) :=
  if passes k m r s x ∧ finish m s x = t then (1 : ℕ) else 0

theorem count_paths (k : Kind) (t : State) (m r : ℕ) (s : State) :
    paths k t m r s = ∑ x : Bits m, takeWord k t m r s x := by
  induction m generalizing r s with
  | zero => simp [paths,takeWord,passes,finish]
  | succ m ih =>
    have e (b : Bool) :
        (∑ y : Bits m, takeWord k t (m+1) r s (Fin.cons b y)) =
        if legal k s b && price k s ≤ r then paths k t m (r-price k s) (shift s b) else 0 := by
      rw [ih]
      by_cases h : legal k s b
      · by_cases g : price k s ≤ r
        · simp [takeWord,passes,finish,h,g]
        · simp [takeWord,passes,finish,h,g]
      · simp [takeWord,passes,finish,h]
    have a := (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp
      (takeWord k t (m+1) r s)
    rw [← a,Fintype.sum_prod_type,Fintype.sum_bool]
    change _ = (∑ y : Bits m, takeWord k t (m+1) r s (Fin.cons true y)) +
        ∑ y : Bits m, takeWord k t (m+1) r s (Fin.cons false y)
    rw [e,e]
    conv => rhs; rw [add_comm]
    rfl

end
end Cycle
