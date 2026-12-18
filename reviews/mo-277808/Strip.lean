import Cliques
namespace Special
open SimpleGraph Finset

def start (z r q i : ℕ) := if i < z then z + i/q*r else i+1
def arc (z r q i j : ℕ) := start z r q i ≤ j ∧ j < start z r q i + r

lemma after {z r q i j : ℕ} (h : arc z r q i j) : i < j ∧ z ≤ j := by
  unfold arc start at h
  split at h <;> omega

def strip (n z r q : ℕ) : SimpleGraph (Fin n) where
  Adj i j := arc z r q i j ∨ arc z r q j i
  symm := by constructor;intro i j; exact Or.symm
  loopless := by
    constructor
    intro i h
    rcases h with h | h <;> exact (Nat.lt_irrefl _) (after h).1

variable {n z r q : ℕ}
lemma directed {i j : Fin n} (h : i < j) (a : (strip n z r q).Adj i j) :
    arc z r q i j := a.resolve_right (fun b => (not_lt_of_ge h.le) (after b).1)

lemma close {z r q i j : ℕ} (a : z ≤ i) (b : i < j) (c : j ≤ i+r) :
    arc z r q i j := by
  unfold arc start
  rw [if_neg (by omega)]
  omega

theorem chord (n z r q : ℕ) : Chordal (strip n z r q) := by
  refine ⟨Equiv.refl _,?_⟩
  intro i j k ij ik jk a b
  change (strip n z r q).Adj j k
  have h := directed ij a
  have g := directed ik b
  rcases lt_or_gt_of_ne jk with u|u
  · exact .inl (close (after h).2 u (by unfold arc at h g;omega))
  · exact .inr (close (after g).2 u (by unfold arc at h g;omega))

lemma cliqueBound (n z r q : ℕ) : (strip n z r q).cliqueNum ≤ r+1 := by
  obtain ⟨s,h⟩ := (strip n z r q).exists_isNClique_cliqueNum
  rw [← h.card_eq]
  rcases s.eq_empty_or_nonempty with e|hs
  · simp [e]
  let i := s.min' hs
  have hi : i ∈ s := min'_mem s hs
  have bound : (s.erase i).card ≤ (Ico (start z r q i) (start z r q i + r)).card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro j hj
    obtain ⟨ne,hj'⟩ := mem_erase.mp hj
    have lt : i < j := lt_of_le_of_ne (min'_le _ _ hj') ne.symm
    exact mem_Ico.mpr (directed lt (h.isClique hi hj' ne.symm))
  rw [Nat.card_Ico,card_erase_of_mem hi] at bound
  omega

lemma localBound (i : Fin n) : loc (strip n z r q) i ≤ r := by
  have e := (extend (G:=strip n z r q) i).trans (cliqueBound n z r q)
  omega
end Special
