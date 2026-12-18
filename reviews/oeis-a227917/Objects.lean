import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Tauto

namespace Plane
open Finset

inductive Tree where
  | nil
  | node (label : ℕ) (left right : Tree)
  deriving DecidableEq

open Tree
abbrev Labels := Finset ℕ

def names : Tree → Labels
  | nil => ∅
  | node r l u => insert r (names l ∪ names u)

/-- Distinct labels. A vertex with two children must precede every descendant. -/
def valid : Tree → Prop
  | nil => True
  | node r l u => valid l ∧ valid u ∧ r ∉ names l ∪ names u ∧
      Disjoint (names l) (names u) ∧
      (l ≠ nil → u ≠ nil → ∀ i ∈ names l ∪ names u, r < i)

def family (s : Labels) := {t | valid t ∧ names t = s}

theorem empty_iff (t : Tree) : names t = ∅ ↔ t = nil := by
  cases t <;> simp [names]

def least (s : Labels) (r : ℕ) := ∀ i ∈ s, r ≤ i
instance (s : Labels) (r : ℕ) : Decidable (least s r) := by unfold least; infer_instance

/-- Possible label sets on the left. -/
def choices (s : Labels) (r : ℕ) : Finset Labels :=
  if least s r then (s.erase r).powerset else {∅,s.erase r}

theorem choice (s : Labels) (r : ℕ) (t : Labels) :
    t ∈ choices s r ↔ t ⊆ s.erase r ∧ (least s r ∨ t = ∅ ∨ t = s.erase r) := by
  unfold choices
  split
  · next h => simp [h]
  · next h =>
    simp only [mem_insert,mem_singleton,h,false_or]
    constructor
    · rintro (rfl|rfl) <;> simp
    · exact And.right

theorem decomposition (s : Labels) (r : ℕ) (l u : Tree) :
    node r l u ∈ family s ↔ r ∈ s ∧ names l ∈ choices s r ∧
      valid l ∧ valid u ∧ names u = s.erase r \ names l := by
  simp only [family,Set.mem_ofPred_eq,valid,names,choice]
  constructor
  · rintro ⟨⟨a,b,c,d,e⟩,rfl⟩
    rw [erase_insert c]
    refine ⟨mem_insert_self _ _,⟨subset_union_left,?_⟩,a,b,?_⟩
    · by_cases h : l = nil
      · exact Or.inr (Or.inl ((empty_iff l).mpr h))
      by_cases g : u = nil
      · right; right; simp [g,names]
      left
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact le_rfl
      exact (e h g i hi).le
    · ext i
      have f : i ∈ names l → i ∉ names u := fun h => Finset.disjoint_left.mp d h
      simp only [mem_sdiff,mem_union]
      tauto
  · rintro ⟨h,⟨sub,c⟩,a,b,hu⟩
    have eq : names l ∪ names u = s.erase r := by
      rw [hu,union_sdiff_of_subset sub]
    refine ⟨⟨a,b,by rw [eq]; simp,by rw [hu]; exact disjoint_sdiff_self_left.symm,?_⟩,by rw [eq,insert_erase h]⟩
    intro hl hr i hi
    rw [eq,mem_erase] at hi
    rcases c with e|e|e
    · exact lt_of_le_of_ne (e _ hi.2) (Ne.symm hi.1)
    · exact False.elim (hl ((empty_iff l).mp e))
    · apply False.elim ∘ hr
      rw [← empty_iff,hu,e,sdiff_self]; rfl

end Plane
