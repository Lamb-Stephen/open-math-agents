import Mathlib.SetTheory.Cardinal.Finite
import Duplicate
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}

def freeEquiv (A B : Type) (m : ℕ) :
    {s : Board (Option A) B m // Loose s} ≃ {s : Board A (Option B) m // Valid s} where
  toFun s := ⟨s.val.map shift,(loose_iff _).mpr s.property⟩
  invFun s := ⟨s.val.map back,(loose_iff _).mp (by
    rw [Sym.map_map,show (shift ∘ back : Row A (Option B) → _) = id from funext shift_back,
      Sym.map_id]; exact s.property)⟩
  left_inv s := by
    apply Subtype.ext
    change (s.val.map shift).map back = s.val
    rw [Sym.map_map,show (back ∘ shift : Row (Option A) B → _) = id from funext back_shift,Sym.map_id]
  right_inv s := by
    apply Subtype.ext
    change (s.val.map back).map shift = s.val
    rw [Sym.map_map,show (shift ∘ back : Row A (Option B) → _) = id from funext shift_back,Sym.map_id]

def joint (A B : Type) (m : ℕ) :
    ({s : Board (Option A) B m // Valid s} ⊕ colliding A B m) ≃
      {s : Board (Option A) B m // Loose s} :=
  Equiv.ofBijective (Sum.elim (fun s => ⟨s.val,((classify _).mp s.property).1⟩)
    (fun s => ⟨s.val,s.property.1⟩)) (by
      constructor
      · rintro (⟨s,hs⟩|⟨s,hs⟩) (⟨t,ht⟩|⟨t,ht⟩) e <;>
          have h : s = t := congrArg Subtype.val e <;> subst t
        · rfl
        · exact (((classify _).mp hs).2 ht.2).elim
        · exact (((classify _).mp ht).2 hs.2).elim
        · rfl
      · rintro ⟨s,h⟩
        by_cases g : ∃ a, Copy s a
        · exact ⟨Sum.inr ⟨s,h,g⟩,rfl⟩
        exact ⟨Sum.inl ⟨s,(classify _).mpr ⟨h,g⟩⟩,rfl⟩)

theorem step (A B : Type) [Fintype A] [Fintype B] (m : ℕ) :
    count (Option A) B m + (Fintype.card A + 1) * count A B m = count A (Option B) m := by
  let e := (Equiv.sumCongr (Equiv.refl _) (doubleEquiv A B m)).trans
    ((joint A B m).trans (freeEquiv A B m))
  have h := Nat.card_congr e
  have opt : Nat.card (Option A) = Nat.card A + 1 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_sum,Nat.card_prod,opt] at h
  unfold count
  simp only [← Nat.card_eq_fintype_card]
  exact h
end
end Covers
