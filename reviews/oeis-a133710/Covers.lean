import Empty
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}

/-- One entry per element of the ground set. Its value lists the cover
labels containing it. Multiset equality forgets just the ground labels. -/
def IsCover (s : Sym (Finset A) m) :=
  (∀ x ∈ s, x.Nonempty) ∧
  (∀ i, ∃ x ∈ s, i ∈ x) ∧
  (∀ i j, (∀ x ∈ s, i ∈ x ↔ j ∈ x) → i = j)

def covers (m k : ℕ) := Fintype.card {s : Sym (Finset (Fin k)) m // IsCover s}

variable {k : ℕ}
def label (e : A ≃ Fin k) : Row A Blank ≃ Finset (Fin k) where
  toFun x := Finset.univ.filter (fun i => x.1 (e.symm i) = true)
  invFun t := (fun a => decide (e a ∈ t),fun _ => false)
  left_inv x := by
    apply Prod.ext
    · funext a; simp
    · funext b; exact Fin.elim0 b
  right_inv t := by ext; simp

theorem label_mem (e : A ≃ Fin k) (x : Row A Blank) (i : Fin k) :
    i ∈ label e x ↔ x.1 (e.symm i) = true := by simp [label]

theorem label_hit (e : A ≃ Fin k) (x : Row A Blank) :
    (label e x).Nonempty ↔ Hit x := by
  constructor
  · rintro ⟨i,h⟩
    exact Or.inl ⟨_,(label_mem e x i).mp h⟩
  · rintro (⟨a,h⟩|⟨b,_⟩)
    · exact ⟨e a,by simpa [label_mem] using h⟩
    · exact Fin.elim0 b

theorem translation (e : A ≃ Fin k) (s : Board A Blank m) :
    IsCover (s.map (label e)) ↔ Valid s := by
  simp only [IsCover,Valid,all_map,ex_map,label_hit,label_mem]
  constructor
  · rintro ⟨h,p,q⟩
    refine ⟨h,fun i => by simpa using p (e i),fun i j g => e.injective ?_⟩
    apply q
    intro x hx
    simp [g x hx]
  · rintro ⟨h,p,q⟩
    exact ⟨h,fun i => p _,fun i j g => e.symm.injective (q _ _ fun x hx => Bool.eq_iff_iff.mpr (g x hx))⟩

theorem to_count [Fintype A] (e : A ≃ Fin k) (m : ℕ) : covers m k = count A Blank m := by
  symm
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Sym.equivCongr (label e)) (fun s => (translation e s).symm)
end
end Covers
