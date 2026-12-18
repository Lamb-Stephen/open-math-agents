import Objects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace Plane
open Finset Plane.Tree

abbrev Builder := Labels → Finset Tree

def Correct (F : Builder) (n : ℕ) :=
  ∀ s : Labels, s.card ≤ n → ∀ t, t ∈ F s ↔ t ∈ family s

def join (F : Builder) (s : Labels) (r : ℕ) (l : Labels) :=
  ((F l) ×ˢ (F (s.erase r \ l))).image (fun p => node r p.1 p.2)

def rooted (F : Builder) (s : Labels) (r : ℕ) :=
  (choices s r).biUnion (join F s r)

def combine (F : Builder) (s : Labels) := s.biUnion (rooted F s)

variable {F : Builder} {s : Labels} {n r : ℕ} {l : Labels}

theorem smaller (hs : s.card = n+1) (hr : r ∈ s) (hl : l ∈ choices s r) :
    l.card ≤ n ∧ (s.erase r \ l).card ≤ n := by
  have h := card_le_card ((choice _ _ _).mp hl).1
  have u := card_le_card (show s.erase r \ l ⊆ s.erase r from sdiff_subset)
  rw [card_erase_of_mem hr,hs] at h u
  exact ⟨h,u⟩

theorem join_mem (hf : Correct F n) (hs : s.card = n+1)
    (hr : r ∈ s) (hl : l ∈ choices s r) (t : Tree) :
    t ∈ join F s r l ↔ ∃ a b, t = node r a b ∧ a ∈ family l ∧ b ∈ family (s.erase r \ l) := by
  obtain ⟨p,q⟩ := smaller hs hr hl
  simp only [join,mem_image,Prod.exists,mem_product,hf _ p,hf _ q]
  constructor
  · rintro ⟨a,b,⟨u,v⟩,rfl⟩
    exact ⟨a,b,rfl,u,v⟩
  · rintro ⟨a,b,rfl,u,v⟩
    exact ⟨a,b,⟨u,v⟩,rfl⟩

theorem combined (hf : Correct F n) (hs : s.card = n+1) (t : Tree) :
    t ∈ combine F s ↔ t ∈ family s := by
  simp only [combine,rooted,mem_biUnion]
  constructor
  · rintro ⟨r,hr,l,hl,h⟩
    obtain ⟨a,b,rfl,⟨u,rfl⟩,v,w⟩ := (join_mem hf hs hr hl _).mp h
    exact (decomposition _ _ _ _).mpr ⟨hr,hl,u,v,w⟩
  · intro h
    cases t with
    | nil =>
      have e : (∅ : Labels) = s := h.2
      rw [← e,card_empty] at hs
      omega
    | node r a b =>
      obtain ⟨hr,hl,u,v,w⟩ := (decomposition _ _ _ _).mp h
      exact ⟨r,hr,names a,hl,(join_mem hf hs hr hl _).mpr ⟨a,b,rfl,⟨u,rfl⟩,v,w⟩⟩

theorem root_card (hf : Correct F n) (hs : s.card = n+1) (hr : r ∈ s) :
    (rooted F s r).card = ∑ l ∈ choices s r, (F l).card * (F (s.erase r \ l)).card := by
  unfold rooted
  rw [card_biUnion]
  · apply sum_congr rfl
    intro l _
    rw [join,card_image_of_injective _ (by
      rintro ⟨a,b⟩ ⟨c,d⟩ e
      simpa using e),card_product]
  · intro l hl k hk ne
    apply Finset.disjoint_left.mpr
    intro t u v
    obtain ⟨a,b,rfl,⟨_,a1⟩,_⟩ := (join_mem hf hs hr hl _).mp u
    obtain ⟨c,d,e,⟨_,a2⟩,_⟩ := (join_mem hf hs hr hk _).mp v
    cases e
    exact ne (a1.symm.trans a2)

theorem combine_card (F : Builder) (s : Labels) :
    (combine F s).card = ∑ r ∈ s, (rooted F s r).card := by
  apply card_biUnion
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro t h g
  simp only [rooted,mem_biUnion,join,mem_image] at h g
  obtain ⟨_,_,x,_,rfl⟩ := h
  obtain ⟨_,_,y,_,e⟩ := g
  exact ne (Tree.node.inj e).1.symm

end Plane
