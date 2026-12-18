import Row
namespace Relu
open Finset
variable {m : ℕ} {b x : V m}

lemma side_lo (u : V m) (h : Box b x) : -loss u b ≤ side u x := by
  unfold loss side
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  have hb := (abs_nonneg _).trans (h i)
  have ha := (abs_le.mp (h i)).2
  have hc := mul_le_mul (le_max_left (-u i) 0)
    (show max (x i) 0 ≤ b i from max_le ha hb) (le_max_right _ _) (le_max_right _ _)
  linarith

lemma side_hi (u : V m) (s : Finset (Fin m)) (h : Box b x)
    (e : ∀ i, 0 < x i → i ∈ s) : side u x ≤ gain u b s := by
  apply sum_le_sum
  intro i _
  split
  · exact mul_le_mul (le_max_left _ _) (max_le (abs_le.mp (h i)).2 ((abs_nonneg _).trans (h i)))
      (le_max_right _ _) (le_max_right _ _)
  · next a =>
    have g := le_of_not_gt (mt (e i) a)
    rw [max_eq_right g,mul_zero]

lemma bounds (u : V m) (h : Box b x) : -best u b ≤ value u x ∧ value u x ≤ loss u b := by
  unfold value
  constructor
  · let s := univ.filter (fun i => 0 < x i)
    apply neg_le_neg
    apply le_trans _ (show balance u b s ≤ best u b from le_sup' (balance u b) (mem_univ s))
    apply min_le_min
    · exact side_hi u s h (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩)
    · apply side_hi u _ (bounded h)
      intro i hi
      rw [Pi.neg_apply] at hi
      simp [s];linarith
  · exact neg_le.mp (le_min (side_lo u h) (side_lo u (bounded h)))

lemma range_hi (u b : V m) (hb : ∀ i, 0 ≤ b i) :
    ∃ x, Box b x ∧ value u x = loss u b := by
  let x := fun i => if u i < 0 then b i else 0
  have h (i) : 0 ≤ x i := by unfold x;split;exact hb i;exact le_rfl
  have a : side u x = -loss u b := by
    unfold side loss
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [max_eq_left (h i)]
    unfold x
    split
    · next h => rw [max_eq_left (by linarith : 0 ≤ -u i)];ring
    · next h => rw [max_eq_right (by linarith : -u i ≤ 0)];ring
  have hx : Box b x := by
    intro i
    rw [abs_of_nonneg (h i)]
    unfold x;split;exact le_rfl;exact hb i
  refine ⟨x,hx,?_⟩
  rw [value,a,min_eq_left (side_lo u (bounded hx)),neg_neg]
end Relu
