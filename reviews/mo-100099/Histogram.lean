import Moments
namespace Mentor
open Finset

lemma evolution (b : ℕ → Bool) (T k : ℕ) :
    count b (T+1) k = count b T k + if depth b (T+1) = k then 1 else 0 := by
  unfold count
  rw [range_add_one]
  by_cases h : depth b (T+1) = k
  · rw [filter_insert,if_pos h,if_pos h,card_insert_of_notMem]
    simp
  rw [filter_insert,if_neg h,if_neg h,Nat.add_zero]

lemma finalCount (b : ℕ → Bool) (T k : ℕ) (h : 2*k ≤ T) :
    count b T k = count b (2*k) k := by
  unfold count
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  have := (bounds b (j+1)).1
  omega

lemma gap (b : ℕ → Bool) (u v : ℕ) (h : u+2 ≤ v) : depth b u < depth b v := by
  have h' : extra b (u/2) ≤ extra b (v/2) :=
    sum_le_sum_of_subset (range_mono (by omega))
  unfold depth
  omega

theorem thin (b : ℕ → Bool) (T k : ℕ) : count b T k ≤ 2 := by
  let s := (range T).filter fun j => depth b (j+1) = k
  change s.card ≤ 2
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  let j := s.min' e
  have hj : depth b (j+1) = k := (mem_filter.mp (min'_mem s e)).2
  have sub : s ⊆ {j,j+1} := by
    intro i hi
    have h : j ≤ i := min'_le _ _ hi
    have he : depth b (i+1) = k := (mem_filter.mp hi).2
    have up : i < j+2 := by
      by_contra! f
      have g := gap b (j+1) (i+1) (by omega)
      omega
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card sub).trans (by simp)

end Mentor
