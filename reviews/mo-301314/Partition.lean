import Row
open Finset
namespace Relu
noncomputable section
variable {m : ℕ} (u b : V m)

def choice (s : Finset (Fin m)) : V m :=
  fun i => if 0 < u i then if i ∈ s then b i else -b i else 0

lemma choiceSide (s : Finset (Fin m)) (hb : ∀ i, 0 ≤ b i) :
    side u (choice u b s) = gain u b s := by
  apply sum_congr rfl
  intro i _
  by_cases a : 0 < u i
  · by_cases h : i ∈ s
    · simp [choice,a,h,max_eq_left a.le,max_eq_left (hb i)]
    · simp [choice,a,h,max_eq_right (neg_nonpos.mpr (hb i))]
  · simp [choice,a,max_eq_right (le_of_not_gt a)]

lemma choiceNeg (s : Finset (Fin m)) : -(choice u b s) = choice u b sᶜ := by
  ext i
  by_cases a : i ∈ s <;> by_cases h : 0 < u i <;> simp [choice,a,h]

lemma range_lo (hb : ∀ i, 0 ≤ b i) :
    ∃ x, Box b x ∧ value u x = -best u b := by
  obtain ⟨s,hs⟩ := witness u b
  refine ⟨choice u b s,?_,?_⟩
  · intro i
    by_cases a : i ∈ s <;> by_cases h : 0 < u i <;>
      simp [choice,a,h,abs_of_nonneg (hb i),hb i]
  · rw [value,choiceNeg,choiceSide u b s hb,choiceSide u b _ hb,hs,balance]
end
end Relu
