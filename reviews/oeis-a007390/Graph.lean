import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
open scoped Fin.NatCast
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

def Indep (U : Finset (Fin n)) := ∀ i ∈ U, i+1 ∉ U
def dist (U V : Finset (Fin n)) := (U \ V).card + (V \ U).card
def Stable (U : Finset (Fin n)) := ∀ V, Indep V → U.card < V.card → 3 < dist U V
def Dom (U : Finset (Fin n)) := ∀ i : Fin n, i ∉ U → i-1 ∈ U ∨ i+1 ∈ U
def Pair (U : Finset (Fin n)) := ∀ i ∈ U, i-2 ∈ U ∨ i+2 ∈ U

theorem prev {U : Finset (Fin n)} (h : Indep U) {i} (hi : i ∈ U) : i-1 ∉ U :=
  fun g => h _ g (by simpa using hi)

theorem shifts (hn : 4 ≤ n) : (1 : Fin n) ≠ 0 ∧ (2 : Fin n) ≠ 0 ∧ (3 : Fin n) ≠ 0 := by
  have e (k : ℕ) (hk : k < n) (hp : 0 < k) : (k : Fin n) ≠ 0 := by
    intro h
    have z := congrArg Fin.val h
    change k%n = 0 at z
    rw [Nat.mod_eq_of_lt hk] at z
    omega
  exact ⟨by simpa using e 1 (by omega) (by omega),by simpa using e 2 (by omega) (by omega),
    by simpa using e 3 (by omega) (by omega)⟩

theorem centered (hn : 4 ≤ n) (i : Fin n) :
    i-1 ≠ i ∧ i+1 ≠ i ∧ i-1 ≠ i+1 ∧ i-2 ≠ i ∧ i+2 ≠ i ∧ i-2 ≠ i+1 ∧ i+2 ≠ i-1 := by
  obtain ⟨a,b,c⟩ := shifts hn
  have r : (1 : Fin n)+1=2 := by norm_num
  have t : (2 : Fin n)+1=3 := by norm_num
  refine ⟨by simp [a],by simp [a],?_,by simp [b],by simp [b],?_,?_⟩
  · intro h
    apply b
    calc
      (2:Fin n) = i+1-(i-1) := by rw [← r]; abel
      _ = 0 := by rw [h,sub_self]
  · intro h
    apply c
    calc
      (3:Fin n) = i+1-(i-2) := by rw [← t]; abel
      _ = 0 := by rw [h,sub_self]
  · intro h
    apply c
    calc
      (3:Fin n) = i+2-(i-1) := by rw [← t]; abel
      _ = 0 := by rw [h,sub_self]
end Cycle
