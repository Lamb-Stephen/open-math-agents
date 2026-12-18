import Graph
open scoped Fin.NatCast
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

variable {U : Finset (Fin n)}

theorem addOne (hn : 4 ≤ n) (h : Indep U) (i : Fin n)
    (a : i-1 ∉ U) (b : i+1 ∉ U) : Indep (insert i U) := by
  intro j hj hj'
  rcases mem_insert.mp hj with rfl|u
  · exact (mem_insert.mp hj').elim (centered hn _).2.1 b
  rcases mem_insert.mp hj' with e|v
  · apply a; rw [← e,add_sub_cancel_right]; exact u
  · exact h j u v

theorem edits (U V : Finset (Fin n)) :
    (U \ V).card + V.card = (V \ U).card + U.card := by
  have a := card_sdiff_add_card_inter U V
  have b := card_sdiff_add_card_inter V U
  rw [inter_comm] at a
  omega

theorem dom_of_stable (hn : 4 ≤ n) (h : Indep U) (s : Stable U) : Dom U := by
  intro i hi
  by_contra! no
  have g := s _ (addOne hn h i no.1 no.2) (by rw [card_insert_of_notMem hi];omega)
  have z := edits U (insert i U)
  rw [card_insert_of_notMem hi,sdiff_eq_empty_iff_subset.mpr (subset_insert i U),card_empty] at z
  unfold dist at g
  rw [sdiff_eq_empty_iff_subset.mpr (subset_insert i U),card_empty] at g
  omega

theorem pair_of_stable (hn : 4 ≤ n) (h : Indep U) (s : Stable U) : Pair U := by
  intro i hi
  by_contra! no
  obtain ⟨a,b,c,d,e,f,g⟩ := centered hn i
  have r : (1 : Fin n)+1=2 := by norm_num
  have j : i-1-1=i-2 := by rw [← r]; abel
  have k : i+1+1=i+2 := by rw [add_assoc,r]
  have h₀ : Indep (U.erase i) := fun t ht hu =>
    h _ (mem_of_mem_erase ht) (mem_of_mem_erase hu)
  have h₁ := addOne hn h₀ (i-1) (by rw [j]; exact fun v => no.1 (mem_of_mem_erase v))
    (by simp)
  have h₂ := addOne hn h₁ (i+1) (by simp [Ne.symm a])
    (by rw [k]; simp [g,no.2])
  let V := insert (i+1) (insert (i-1) (U.erase i))
  have hv : V.card = U.card + 1 := by
    have u : i-1 ∉ U.erase i := fun z => prev h hi (mem_of_mem_erase z)
    have v : i+1 ∉ insert (i-1) (U.erase i) := by simp [Ne.symm c,h i hi]
    unfold V
    rw [card_insert_of_notMem v,card_insert_of_notMem u,card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have sub : U \ V ⊆ {i} := by
    intro t ht
    obtain ⟨u,v⟩ := mem_sdiff.mp ht
    simp only [mem_singleton]
    by_contra q
    exact v (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨q,u⟩)))
  have bound := card_le_card sub
  rw [card_singleton] at bound
  have z := edits U V
  have w : 3 < dist U V := s V h₂ (by omega)
  unfold dist at w
  omega
end Cycle
