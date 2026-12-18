import Classify
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}

def drop (x : Row (Option A) B) : Row A B := (fun i => x.1 (some i),x.2)
def add (a : Option A) (x : Row A B) : Row (Option A) B :=
  (fun j => j.elim (a.elim false x.1) x.1,x.2)

theorem drop_add (a : Option A) (x : Row A B) : drop (add a x) = x := rfl

theorem add_drop {s : Board (Option A) B m} {a} (c : Copy s a) :
    (s.map drop).map (add a) = s := by
  rw [Sym.map_map]
  refine (Sym.map_congr (g:=id) ?_).trans (Sym.map_id _)
  intro x hx
  apply Prod.ext
  · funext i; cases i
    · exact (c x hx).symm
    · rfl
  · rfl

theorem hit_add (a : Option A) (x : Row A B) : Hit (add a x) ↔ Hit x := by
  constructor
  · rintro (⟨_|i,h⟩|h)
    · cases a with
      | none => contradiction
      | some j => exact Or.inl ⟨j,h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr h
  · rintro (⟨i,h⟩|h)
    · exact Or.inl ⟨some i,h⟩
    exact Or.inr h

theorem added (a : Option A) (s : Board A B m) :
    Loose (s.map (add a)) ↔ Valid s := by
  simp only [Loose,all_map,ex_map,hit_add]
  rfl

theorem copied (a : Option A) (s : Board A B m) : Copy (s.map (add a)) a := by
  rw [Copy, all_map]
  intro x _
  rfl

theorem dropped {s : Board (Option A) B m} {a} (c : Copy s a) (h : Loose s) :
    Valid (s.map drop) := by
  rw [← added a,add_drop c]
  exact h

abbrev colliding (A B : Type) (m : ℕ) :=
  {s : Board (Option A) B m // Loose s ∧ ∃ a, Copy s a}

def doubleEquiv (A B : Type) (m : ℕ) :
    (Option A × {s : Board A B m // Valid s}) ≃ colliding A B m :=
  Equiv.ofBijective (fun p => ⟨p.2.val.map (add p.1),(added _ _).mpr p.2.property,⟨p.1,copied _ _⟩⟩) (by
    constructor
    · rintro ⟨a,⟨s,hs⟩⟩ ⟨b,⟨t,ht⟩⟩ e
      have eq : s.map (add a) = t.map (add b) := congrArg Subtype.val e
      have c := copied b t
      rw [← eq] at c
      have e₁ := unique ((added a s).mpr hs) (copied a s) c
      subst b
      have e₂ : s = t := Sym.map_injective (Function.LeftInverse.injective (drop_add a)) m eq
      subst t
      rfl
    · rintro ⟨s,hs,⟨a,c⟩⟩
      exact ⟨⟨a,⟨s.map drop,dropped c hs⟩⟩,Subtype.ext (add_drop c)⟩)
end
end Covers
