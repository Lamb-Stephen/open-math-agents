import EnumCycle
import Graph
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
open scoped Fin.NatCast
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

open Kind
def vertices (x : Bits n) := univ.filter (fun i => x i = true)

def words (n : ℕ) : Bits n ≃ Finset (Fin n) where
  toFun := vertices
  invFun U i := decide (i ∈ U)
  left_inv x := by funext i; simp [vertices]
  right_inv U := by ext i; simp [vertices]

theorem index (i : Fin n) (j : ℕ) : idx n (i.val+j) = i+j := by
  apply Fin.ext
  rw [Fin.val_add]
  change (i.val+j)%n = (i.val+j%n)%n
  simp

theorem atIndex (x : Bits n) (i : Fin n) (j : ℕ) :
    bit x (i.val+j) = true ↔ i+j ∈ vertices x := by
  simp [bit,index,vertices]

theorem atBase (x : Bits n) (i : Fin n) :
    bit x i.val = true ↔ i ∈ vertices x := by simpa using atIndex x i 0

omit [NeZero n] in
theorem forEach (p : ℕ → Prop) : (∀ i < n, p i) ↔ ∀ i : Fin n, p i.val :=
  ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem basic (k : Kind) (hk : k ≠ third) (x : Bits n) :
    (∀ i < n, localOK k x i) ↔ Indep (vertices x) := by
  rw [forEach]
  unfold Indep
  apply forall_congr'
  intro i
  rw [← atBase,show i+1 = i+(↑(1 : ℕ) : Fin n) by simp,← atIndex]
  cases k <;> simp_all [localOK,legal,window] <;> cases bit x i.val <;> simp

theorem triple (x : Bits n) :
    (∀ i < n, localOK third x i) ↔ ∀ i : Fin n,
      (i ∈ vertices x → i+1 ∉ vertices x) ∧
      (i ∈ vertices x ∨ i+1 ∈ vertices x ∨ i+2 ∈ vertices x) ∧
      (i ∈ vertices x ∨ i+1 ∈ vertices x ∨ i+3 ∈ vertices x ∨ i+4 ∈ vertices x) := by
  rw [forEach]
  apply forall_congr'
  intro i
  have a : idx n i.val = i := by simpa using index i 0
  simp [localOK,legal,window,vertices,bit,a,index,or_assoc]

  cases x i <;> simp
end Cycle
