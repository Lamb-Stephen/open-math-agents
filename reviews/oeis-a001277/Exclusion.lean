import Forced

namespace Runs
open Finset
noncomputable section
open scoped Classical

def avoid : ℕ → ℕ → ℤ
  | r,0 => r.factorial
  | r,b+1 => avoid r b - avoid (r-1) b

variable {α : Type} (s : Finset α) (p : ℕ → α → Prop)

def constrained (b c : Pool) :=
  s.filter fun x => (∀ i ∈ b, p i x) ∧ (∀ i ∈ c, ¬p i x)

theorem inclusion (u : Pool) (n : ℕ)
    (h : ∀ b : Pool, b ⊆ u → (s.filter fun x => ∀ i ∈ b, p i x).card = (n-b.card).factorial)
    (c b : Pool) (hb : b ⊆ u) (hc : c ⊆ u) (hd : Disjoint b c) :
    ((constrained s p b c).card : ℤ) = avoid (n-b.card) c.card := by
  induction c using Finset.induction_on generalizing b with
  | empty =>
    simp only [constrained,notMem_empty,IsEmpty.forall_iff,implies_true,and_true,card_empty]
    rw [h _ hb,avoid]
  | @insert i c hi ih =>
    have ib : i ∉ b := fun g => disjoint_left.mp hd g (mem_insert_self _ _)
    have cu : c ⊆ u := (subset_insert _ _).trans hc
    have bu : insert i b ⊆ u := insert_subset (hc (mem_insert_self _ _)) hb
    have d : Disjoint b c := hd.mono_right (subset_insert _ _)
    have e : Disjoint (insert i b) c := disjoint_insert_left.mpr ⟨hi,d⟩
    have a := ih b hb cu d
    have z := ih (insert i b) bu cu e
    rw [card_insert_of_notMem ib,show n-(b.card+1)=n-b.card-1 by omega] at z
    rw [card_insert_of_notMem hi,avoid,← a,← z]
    have g := card_filter_add_card_filter_not (s := constrained s p b c) (p i)
    have f : (constrained s p b c).filter (p i) = constrained s p (insert i b) c := by
      ext x; simp only [constrained,mem_filter,forall_mem_insert]; tauto
    have v : (constrained s p b c).filter (fun x => ¬ p i x) = constrained s p b (insert i c) := by
      ext x; simp only [constrained,mem_filter,forall_mem_insert]; tauto
    rw [f,v] at g
    omega

def fiber (n : ℕ) (b : Pool) := (perms (range n)).filter fun l =>
  ∀ i < n-1, bond i l ↔ i ∈ b

theorem fiber_size (n : ℕ) (b : Pool) (hb : b ⊆ range (n-1)) :
    ((fiber n b).card : ℤ) = avoid (n-b.card) (n-b.card-1) := by
  have v : ∀ t : Pool, t ⊆ range (n-1) →
      ((perms (range n)).filter fun l => ∀ i ∈ t, bond i l).card = (n-t.card).factorial := by
    intro t ht
    have f : fits (range n) t := by
      intro i hi
      have := mem_range.mp (ht hi)
      simp only [mem_range]; omega
    simpa only [forced,card_range] using forced_size t _ f
  have h := inclusion (perms (range n)) bond (range (n-1)) n v
    (range (n-1) \ b) b hb sdiff_subset disjoint_sdiff_self_left.symm
  rw [card_sdiff_of_subset hb,card_range,show n-1-b.card=n-b.card-1 by omega] at h
  rw [← h]
  have e : fiber n b = constrained (perms (range n)) bond b (range (n-1) \ b) := by
    ext l
    simp only [fiber,constrained,mem_filter,mem_sdiff,mem_range]
    apply and_congr_right
    intro _
    constructor
    · intro g
      exact ⟨fun i hi => (g i (mem_range.mp (hb hi))).mpr hi,fun i hi h => hi.2 ((g i hi.1).mp h)⟩
    · rintro ⟨g,f⟩ i hi
      exact ⟨fun x => Classical.byContradiction fun y => f i ⟨hi,y⟩ x,g i⟩
  rw [e]

end
end Runs
