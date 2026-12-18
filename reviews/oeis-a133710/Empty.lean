import Patterns
import Mathlib.Data.Fintype.BigOperators
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}

abbrev Blank := Fin 0
def zeroRow (B : Type) : Row Blank B := (fun _ => false,fun _ => false)

theorem covered (x : Row Blank B) : Hit x ↔ x ≠ zeroRow B := by
  constructor
  · rintro (⟨i,_⟩|⟨j,h⟩) e
    · exact Fin.elim0 i
    · subst x; contradiction
  · intro ne
    right
    by_contra! no
    apply ne
    exact Prod.ext (funext fun i => Fin.elim0 i) (funext fun j => by simpa [zeroRow] using no j)

theorem none_valid (s : Board Blank B m) :
    Valid s ↔ ∀ x ∈ s, x ≠ zeroRow B := by
  simp [Valid,covered,Blank]

def rowsEquiv (B : Type) (m : ℕ) :
    Sym {x : Row Blank B // x ≠ zeroRow B} m ≃ {s : Board Blank B m // Valid s} where
  toFun t := ⟨t.map Subtype.val, (none_valid _).mpr ((all_map _ _ _).mpr (fun x _ => x.property))⟩
  invFun s := s.val.attach.map fun x => ⟨x.val,(none_valid _).mp s.property x.val x.property⟩
  left_inv t := by
    apply Sym.map_injective (Subtype.val_injective) _
    simp only [Sym.map_map]
    exact Sym.attach_map_coe _
  right_inv s := by
    apply Subtype.ext
    simp only [Sym.map_map]
    exact Sym.attach_map_coe _

theorem base (B : Type) [Fintype B] (m : ℕ) :
    count Blank B m = (2 ^ Fintype.card B - 1 + m - 1).choose m := by
  unfold count
  refine (Fintype.card_congr (rowsEquiv B m).symm).trans ?_
  rw [Sym.card_sym_eq_choose]
  simp [Fintype.card_subtype_compl, Fintype.card_fun,Blank]
end
end Covers
