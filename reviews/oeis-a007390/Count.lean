import Sets
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

noncomputable section
open scoped Classical
open Kind

omit [NeZero n] in
theorem split_count (p q r : Finset (Fin n) → Prop)
    (h : ∀ U, p U ↔ q U ∨ r U) (d : ∀ U, q U → r U → False) :
    (keep p).card = (keep q).card + (keep r).card := by
  have eq : keep p = keep q ∪ keep r := by ext U; simp [keep,h]
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun {U} a b => d U (mem_filter.mp a).2 (mem_filter.mp b).2

theorem plus_count (hn : 4 ≤ n) :
    total third n = (keep (n:=n) plus).card + total tight n := by
  rw [← asSets hn third (fun U => Indep U ∧ Stable U) (thirdOK hn),← count_full hn]
  apply split_count
  · intro U
    constructor
    · rintro ⟨a,b⟩
      by_cases e : full U
      · exact Or.inr e
      exact Or.inl ⟨a,(strict_iff hn a).mpr e,b⟩
    · rintro (⟨a,_,b⟩|g)
      · exact ⟨a,b⟩
      exact ⟨g.1,full_stable g⟩
  · exact fun _ h => (strict_iff hn h.1).mp h.2.1

theorem minus_count (hn : 4 ≤ n) :
    total plain n = (keep (n:=n) minus).card + total tight n + 1 := by
  have p : (keep (n:=n) Indep).card = total plain n := by
    apply asSets hn
    intro x
    rw [accepts,basic plain (by decide)]
    simp [price]
  have one : (keep (fun U : Finset (Fin n) => U = ∅)).card = 1 := by
    have eq : keep (fun U : Finset (Fin n) => U = ∅) = {∅} := by ext; simp [keep]
    rw [eq,card_singleton]
  rw [← p,← count_full hn,← one]
  let q := fun U : Finset (Fin n) => Indep U ∧ U.Nonempty
  have e : (keep q).card = (keep (n:=n) minus).card + (keep (n:=n) full).card := by
    apply split_count
    · intro U
      constructor
      · rintro ⟨a,b⟩
        by_cases f : full U
        · exact Or.inr f
        exact Or.inl ⟨a,(strict_iff hn a).mpr f,b⟩
      · rintro (⟨a,_,b⟩|g)
        · exact ⟨a,b⟩
        exact ⟨g.1,card_pos.mp (by rw [g.2];omega)⟩
    · exact fun _ h => (strict_iff hn h.1).mp h.2.1
  rw [← e]
  apply split_count
  · intro U
    by_cases h : U = ∅
    · subst U; simp [Indep]
    simp [q,h,nonempty_iff_ne_empty]
  · exact fun _ h g => h.2.ne_empty g
end
end Cycle
