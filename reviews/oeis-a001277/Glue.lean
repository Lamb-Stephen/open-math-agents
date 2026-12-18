import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

namespace Runs
abbrev Word := List ℕ
abbrev Pool := Finset ℕ

noncomputable def perms (s : Pool) := s.toList.permutations.toFinset

theorem in_perms (s : Pool) (l : Word) :
    l ∈ perms s ↔ l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ s := by
  rw [perms,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList,fun i => h.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨a,b⟩
    exact (List.perm_ext_iff_of_nodup a s.nodup_toList).mpr fun i =>
      (b i).trans Finset.mem_toList.symm

theorem size (s : Pool) : (perms s).card = s.card.factorial := by
  rw [perms,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations,Finset.length_toList]

/-- The value i is immediately followed by i+1. -/
def bond (i : ℕ) : Word → Prop
  | [] => False
  | x :: l => (x = i ∧ l.head? = some (i+1)) ∨ bond i l

def expand (i : ℕ) : Word → Word
  | [] => []
  | x :: l => if x = i then x :: (i+1) :: l else x :: expand i l

theorem head (t : ℕ) (l : Word) : (expand t l).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons x l => rw [expand]; split <;> rfl

theorem lower {t i : ℕ} (h : i < t) (l : Word) : bond i (expand t l) ↔ bond i l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [expand]
    split
    · next e => simp [bond,e,show t ≠ i by omega,show t+1 ≠ i by omega]
    · rw [bond,bond,head,ih]

theorem added {t : ℕ} {l : Word} (h : t ∈ l) : bond t (expand t l) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [expand]
    split
    · next e => exact Or.inl ⟨e,rfl⟩
    · next e => exact Or.inr (ih ((List.mem_cons.mp h).resolve_left (Ne.symm e)))

theorem expanded {t : ℕ} {l : Word} (h : t ∈ l) :
    (expand t l).Perm ((t+1)::l) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [expand]
    split
    · exact List.Perm.swap _ _ _
    · next e =>
      exact (List.Perm.cons x (ih ((List.mem_cons.mp h).resolve_left (Ne.symm e)))).trans
        (List.Perm.swap _ _ _)

theorem cancel {t : ℕ} {l : Word} (h : t+1 ∉ l) : (expand t l).erase (t+1) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [expand]
    split
    · simp [List.erase_cons_tail (show ¬(x == t+1) = true by simp [Ne.symm h.1])]
    · rw [List.erase_cons_tail (show ¬(x == t+1) = true by simp [Ne.symm h.1]),ih h.2]

theorem restore {t : ℕ} {l : Word} (d : l.Nodup) (h : bond t l) :
    expand t (l.erase (t+1)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp d
    rw [bond] at h
    rcases h with ⟨rfl,u⟩|b
    · cases l with
      | nil => simp at u
      | cons y l =>
        simp at u
        subst y
        simp [List.erase_cons_tail,expand]
    · have mem : ∀ w : Word, bond t w → t ∈ w ∧ t+1 ∈ w := by
        intro w
        induction w with
        | nil => simp [bond]
        | cons y ys hyp =>
          rw [bond]
          rintro (⟨rfl,e⟩|z)
          · cases ys <;> simp_all
          · exact ⟨List.mem_cons_of_mem _ (hyp z).1,List.mem_cons_of_mem _ (hyp z).2⟩
      have e : t+1 ≠ x := by rintro rfl; exact hx (mem l b).2
      have f : x ≠ t := by rintro rfl; exact hx (mem l b).1
      rw [List.erase_cons_tail (show ¬(x == t+1) = true by simp [Ne.symm e]),expand,if_neg f,ih hl b]

end Runs
