import Strip
namespace Special
open SimpleGraph Finset
variable {n z r q : ℕ}

lemma many (i : Fin n) (hz : z+r ≤ i.val) (hn : i.val+r < n)
    (a : ℕ) (ha : a+q ≤ z) (h : ∀ j ∈ Ico a (a+q), arc z r q j i.val) :
    q + r + r ≤ deg (strip n z r q) i := by
  classical
  let u := Ico a (a+q)
  let v := Ico (i.val-r) i.val
  let w := Ico (i.val+1) (i.val+1+r)
  have d : Disjoint u v := by
    apply Finset.disjoint_left.mpr
    intro j hu hv
    have := (mem_Ico.mp hu).2
    have := (mem_Ico.mp hv).1
    omega
  have e : Disjoint (u ∪ v) w := by
    apply Finset.disjoint_left.mpr
    intro j hj hw
    have := (mem_Ico.mp hw).1
    rcases mem_union.mp hj with hu|hv
    · have := (mem_Ico.mp hu).2
      omega
    · have := (mem_Ico.mp hv).2
      omega
  have card : (u ∪ v ∪ w).card = q+r+r := by
    rw [card_union_of_disjoint e,card_union_of_disjoint d]
    unfold u v w
    simp only [Nat.card_Ico]
    omega
  let s := ((strip n z r q).neighborSet i).toFinset
  unfold deg
  rw [Set.ncard_eq_toFinset_card',← card]
  change _ ≤ s.card
  rw [← card_image_of_injective s Fin.val_injective]
  apply card_le_card
  intro j hj
  have hjn : j < n := by
    simp only [u,v,w,mem_union,mem_Ico] at hj
    omega
  refine mem_image.mpr ⟨⟨j,hjn⟩,?_,rfl⟩
  unfold s
  rw [Set.mem_toFinset,mem_neighborSet]
  rcases mem_union.mp hj with hu|hw
  · rcases mem_union.mp hu with hl|hv
    · exact .inr (h j hl)
    · obtain ⟨b,c⟩ := mem_Ico.mp hv
      exact .inr (close (by simp;omega) c (by simp;omega))
  · obtain ⟨b,c⟩ := mem_Ico.mp hw
    exact .inl (close (by omega) (by simp;omega) (by simp;omega))

theorem interior (b : ℕ) (hr : 0 < r) (hq : 0 < q)
    (i : Fin (b*q + b*r)) (left : b*q+r ≤ i.val) (right : i.val+r < b*q+b*r) :
    q+r+r ≤ deg (strip _ (b*q) r q) i := by
  let j := (i.val-b*q)/r
  have a : j < b := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
  have u : j*r ≤ i.val-b*q := Nat.div_mul_le_self _ _
  have v : i.val-b*q < (j+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self j)
  apply many i left right (j*q) (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ a)
  intro x hx
  obtain ⟨l,g⟩ := mem_Ico.mp hx
  have y : x/q = j := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_mul];exact g
    · exact (Nat.le_div_iff_mul_le hq).mpr l
  have p : x < b*q := g.trans_le (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ a)
  unfold arc start
  rw [if_pos p,y]
  rw [Nat.succ_mul] at v
  omega
end Special
