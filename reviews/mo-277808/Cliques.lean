import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Special vertices in chordal graphs

Source: https://mathoverflow.net/questions/277808
Credit: @marcusbuffett

For finite graphs, chordality is equivalently the existence of a perfect
elimination ordering. The degree is the number of vertices in the neighborhood.
-/

namespace Special

/-- A perfect elimination ordering witnesses that the graph is chordal. -/
def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j k, i < j → i < k → j ≠ k →
    G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k)

noncomputable def goodCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v =>
    (G.neighborSet v).ncard ≤ k * (G.induce (G.neighborSet v)).cliqueNum).card


open SimpleGraph Finset
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def loc (G : SimpleGraph (Fin n)) (v : Fin n) := (G.induce (G.neighborSet v)).cliqueNum
def deg (G : SimpleGraph (Fin n)) (v : Fin n) := (G.neighborSet v).ncard

lemma below {S : Finset (Fin n)} (hs : G.IsClique S) (v : Fin n) (hv : v ∈ S) :
    S.card ≤ loc G v + 1 := by
  classical
  let p := fun w => w ∈ G.neighborSet v
  have eq : S.filter p = S.erase v := by
    ext i
    simp only [mem_filter,p,mem_neighborSet,mem_erase]
    exact ⟨fun e => ⟨e.2.ne.symm,e.1⟩,fun e => ⟨e.2,hs hv e.2 e.1.symm⟩⟩
  have c : (G.induce (G.neighborSet v)).IsNClique (S.erase v).card (S.subtype p) := by
    rw [isNClique_induce_iff, subtype_map]
    rw [show S.filter (fun x => x ∈ G.neighborSet v) = S.erase v from eq]
    exact ⟨fun _ a _ b h => hs (mem_of_mem_erase a) (mem_of_mem_erase b) h,rfl⟩
  have b : (S.subtype p).card ≤ loc G v := c.isClique.card_le_cliqueNum
  rw [card_subtype,eq,card_erase_of_mem hv] at b
  omega

lemma extend (v : Fin n) : loc G v + 1 ≤ G.cliqueNum := by
  obtain ⟨s,hs⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  rw [isNClique_induce_iff] at hs
  let t := s.map (Function.Embedding.subtype (fun i => i ∈ G.neighborSet v))
  have adj : ∀ i ∈ t, G.Adj v i := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact a.property
  have e : v ∉ t := fun h => (adj v h).ne rfl
  have c : G.IsClique (↑(insert v t : Finset _) : Set (Fin n)) := by
    rw [coe_insert]
    exact hs.isClique.insert (fun i hi _ => adj i hi)
  have b := c.card_le_cliqueNum
  rw [card_insert_of_notMem e,show t.card=loc G v from hs.card_eq] at b
  exact b
end
end Special
