import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}

abbrev Row (A B : Type) := (A → Bool) × (B → Bool)
abbrev Board (A B : Type) (m : ℕ) := Sym (Row A B) m

def Hit (x : Row A B) := (∃ i, x.1 i = true) ∨ (∃ j, x.2 j = true)

def Valid (s : Board A B m) :=
  (∀ x ∈ s, Hit x) ∧
  (∀ i, ∃ x ∈ s, x.1 i = true) ∧
  (∀ i j, (∀ x ∈ s, x.1 i = x.1 j) → i = j)

def count (A B : Type) [Fintype A] [Fintype B] (m : ℕ) :=
  Fintype.card {s : Board A B m // Valid s}

def shift (x : Row (Option A) B) : Row A (Option B) :=
  (fun i => x.1 (some i),fun j => j.elim (x.1 none) x.2)
def back (x : Row A (Option B)) : Row (Option A) B :=
  (fun i => i.elim (x.2 none) x.1,fun j => x.2 (some j))

theorem hit_shift (x : Row (Option A) B) : Hit (shift x) ↔ Hit x := by
  simp [Hit,shift,Option.exists]
  tauto

theorem back_shift (x : Row (Option A) B) : back (shift x) = x := by
  apply Prod.ext
  · funext i; cases i <;> rfl
  · rfl
theorem shift_back (x : Row A (Option B)) : shift (back x) = x := by
  apply Prod.ext
  · rfl
  · funext i; cases i <;> rfl

theorem all_map {α β : Type} (f : α → β) (s : Sym α m) (p : β → Prop) :
    (∀ x ∈ s.map f, p x) ↔ ∀ x ∈ s, p (f x) := by
  simp only [Sym.mem_map]
  constructor
  · exact fun h x hx => h _ ⟨x,hx,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩; exact h x hx

theorem ex_map {α β : Type} (f : α → β) (s : Sym α m) (p : β → Prop) :
    (∃ x ∈ s.map f, p x) ↔ ∃ x ∈ s, p (f x) := by
  simp only [Sym.mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩; exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩; exact ⟨_,⟨x,hx,rfl⟩,h⟩
end
end Covers
