import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

namespace Cube
open Finset
open scoped symmDiff

abbrev V (m : ℕ) := Finset (Fin m)
variable {m : ℕ}

/-- An (m+1)-bit vector is its first bit and the set of remaining ones. -/
abbrev Bits (m : ℕ) := Bool × V m
def flip (x : Bits m) : Bits m := (!x.1,x.2ᶜ)
def rep (x : Bits m) : V m := if x.1 then x.2ᶜ else x.2

theorem fibers (x y : Bits m) : rep x = rep y ↔ x = y ∨ x = flip y := by
  rcases x with ⟨b,u⟩
  rcases y with ⟨c,v⟩
  cases b <;> cases c <;> simp [rep,flip]
  constructor <;> intro h
  · rw [← h,compl_compl]
  · rw [h,compl_compl]

def single (i : Fin m) : V m := {i}
def moves (m : ℕ) : Finset (V m) := insert univ (univ.image single)
def Adj (x y : V m) := x ∆ y ∈ moves m

def shift (x : V m) : V m ≃ V m where
  toFun y := x ∆ y
  invFun y := x ∆ y
  left_inv y := by dsimp only; rw [← symmDiff_assoc,symmDiff_self,bot_symmDiff]
  right_inv y := by dsimp only; rw [← symmDiff_assoc,symmDiff_self,bot_symmDiff]

theorem cancel (x y : V m) : x ∆ (x ∆ y) = y := (shift x).left_inv y

theorem inv (x : V m) : x ∆ univ = xᶜ := symmDiff_top x

theorem move_iff (x y : V m) : Adj x y ↔ y = xᶜ ∨ ∃ i : Fin m, y = x ∆ {i} := by
  simp only [Adj,moves,mem_insert,mem_image,mem_univ,true_and,single]
  constructor
  · rintro (h|⟨i,h⟩)
    · left; rw [← inv,← h,cancel]
    · exact Or.inr ⟨i,by rw [h,cancel]⟩
  · rintro (rfl|⟨i,rfl⟩)
    · left; rw [← inv,cancel]
    · exact Or.inr ⟨i,(cancel _ _).symm⟩

def Edge (x y : Bits m) : Prop :=
  y = (!x.1,x.2) ∨ ∃ i : Fin m, y = (x.1,x.2 ∆ {i})

theorem quotient_edge (u v : V m) :
    Adj u v ↔ ∃ x y : Bits m, rep x = u ∧ rep y = v ∧ Edge x y := by
  rw [move_iff]
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨(false,u),(true,u),rfl,rfl,Or.inl rfl⟩
    · exact ⟨(false,u),(false,u ∆ {i}),rfl,rfl,Or.inr ⟨i,rfl⟩⟩
  · rintro ⟨⟨b,z⟩,y,rfl,rfl,h⟩
    rcases h with rfl|⟨i,rfl⟩
    · left; cases b <;> simp [rep]
    · right; refine ⟨i,?_⟩
      cases b
      · rfl
      · change (z ∆ {i})ᶜ = zᶜ ∆ {i}
        rw [← inv,← inv,symmDiff_assoc,symmDiff_assoc,symmDiff_comm ({i} : V m)]

theorem move_count (h : 2 ≤ m) : (moves m).card = m+1 := by
  have u : (univ : V m) ∉ univ.image single := by
    intro hu
    obtain ⟨i,_,hi⟩ := mem_image.mp hu
    have := congrArg Finset.card hi
    simp [single] at this
    omega
  rw [moves,card_insert_of_notMem u,card_image_of_injective _ (by
    intro i j e; simpa [single] using e),card_univ,Fintype.card_fin]

end Cube
