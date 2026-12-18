import Two
import SingleFormula

namespace Runs
open Finset
noncomputable section
open scoped Classical

def one (n : ℕ) (l : Word) : Prop :=
  ∃ a b : ℕ, a < b ∧ b < n ∧ ∀ i < n-1, bond i l ↔ a ≤ i ∧ i < b

def countOne (n : ℕ) : ℤ := ((perms (range n)).filter (one n)).card

abbrev Position := Σ _ : ℕ, ℕ

def windows (n : ℕ) : Finset Position :=
  (Ico 1 n).sigma fun k => range (n-k)

def window (p : Position) := Ico p.2 (p.2+p.1)

theorem within {p : Position} {n : ℕ} (hp : p ∈ windows n) :
    0 < p.1 ∧ p.2+p.1 < n := by
  simp only [windows,mem_sigma,mem_Ico,mem_range] at hp
  omega

theorem valid {p : Position} {n : ℕ} (hp : p ∈ windows n) : window p ⊆ range (n-1) := by
  have := within hp
  intro i hi
  rw [window,mem_Ico] at hi
  rw [mem_range]; omega

theorem unique {p q : Position} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : window p = window q) : p = q := by
  obtain ⟨k,i⟩ := p
  obtain ⟨r,j⟩ := q
  dsimp only at hp hq
  have e (x : ℕ) : (i ≤ x ∧ x < i+k) ↔ (j ≤ x ∧ x < j+r) := by
    simpa [window] using (show x ∈ window ⟨k,i⟩ ↔ x ∈ window ⟨r,j⟩ by rw [h])
  have a : i=j := by have := e i; have := e j; omega
  have b : k=r := by have := e (i+k); have := e (j+r); omega
  subst_vars; rfl

theorem single_count (n : ℕ) : countOne n = Single.a n := by
  let f := fun p => fiber n (window p)
  have e : (perms (range n)).filter (one n) = (windows n).biUnion f := by
    ext l
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨h,a,b,u,v,t⟩
      refine ⟨⟨b-a,a⟩,by simp [windows]; omega,mem_filter.mpr ⟨h,?_⟩⟩
      simpa [window,Nat.add_sub_of_le u.le] using t
    · rintro ⟨p,hp,h⟩
      have := within hp
      obtain ⟨l1,l2⟩ := mem_filter.mp h
      exact ⟨l1,p.2,p.2+p.1,by omega,by omega,by simpa [window] using l2⟩
  have g : (↑(windows n) : Set Position).PairwiseDisjoint f := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro l x y
    exact ne (unique (within hp).1 (within hq).1 (recover (valid hp) (valid hq) x y))
  rw [countOne,e,card_biUnion g,Nat.cast_sum]
  have v : (∑ p ∈ windows n, ((f p).card : ℤ)) =
      ∑ p ∈ windows n, avoid (n-p.1) (n-p.1-1) := by
    apply sum_congr rfl
    intro p hp
    unfold f
    rw [fiber_size _ _ (valid hp),window,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [v,windows,sum_sigma]
  rfl

end
end Runs
