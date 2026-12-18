import Improve
open scoped Fin.NatCast
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

theorem stable_of_local (hn : 4 ≤ n) {U : Finset (Fin n)} (d : Dom U) (p : Pair U) :
    Stable U := by
  intro V hV bigger
  by_contra! hs
  unfold dist at hs
  have bal := edits U V
  have adj : ∀ j ∈ V \ U, ∃ i ∈ U \ V, j = i-1 ∨ j = i+1 := by
    intro j hj
    obtain ⟨v,u⟩ := mem_sdiff.mp hj
    rcases d j u with a|a
    · exact ⟨j-1,mem_sdiff.mpr ⟨a,prev hV v⟩,Or.inr (by simp)⟩
    · exact ⟨j+1,mem_sdiff.mpr ⟨a,hV _ v⟩,Or.inl (by simp)⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (V \ U).card by omega)
  obtain ⟨i,hi,_⟩ := adj j hj
  have := card_pos.mpr (show (U \ V).Nonempty from ⟨i,hi⟩)
  have uniq : ∀ a ∈ U \ V, a = i := fun a ha =>
    card_le_one.mp (by omega : (U \ V).card ≤ 1) a ha i hi
  have sub : V \ U ⊆ {i-1,i+1} := by
    intro a ha
    obtain ⟨b,hb,e⟩ := adj a ha
    rw [uniq b hb] at e
    simpa using e
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (by simp [(centered hn i).2.2.1]),card_singleton]
    omega)
  have keep (a : Fin n) (ha : a ∈ U) (ne : a ≠ i) : a ∈ V := by
    by_contra hv
    exact ne (uniq a (mem_sdiff.mpr ⟨ha,hv⟩))
  have r : (1 : Fin n)+1=2 := by norm_num
  rcases p i (mem_sdiff.mp hi).1 with b|b
  · have m : i-1 ∈ V := (mem_sdiff.mp (show i-1 ∈ V \ U by rw [eq]; simp)).1
    exact prev hV m (by rw [sub_sub,r]; exact keep _ b (centered hn i).2.2.2.1)
  · have m : i+1 ∈ V := (mem_sdiff.mp (show i+1 ∈ V \ U by rw [eq]; simp)).1
    exact hV _ m (by rw [add_assoc,r]; exact keep _ b (centered hn i).2.2.2.2.1)
end Cycle
