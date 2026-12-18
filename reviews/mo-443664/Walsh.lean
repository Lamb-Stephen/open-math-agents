import DataCube
namespace Cube
open Finset
noncomputable section
lemma sum_div {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i)/d = ∑ i ∈ s, f i/d := by simp only [div_eq_mul_inv,sum_mul]
def scaled (A : Mat ℤ) : Mat ℝ := fun i j => A i j / (3:ℝ)
def dual (X : Mat ℝ) : Mat ℝ :=
  fun i j => (∑ a, ∑ b, (H a i : ℝ)*H b j*X a b)/8

structure DS (X : Mat ℝ) : Prop where
  nn : ∀ i j, 0 ≤ X i j
  rows : ∀ i, ∑ j, X i j = 1
  cols : ∀ j, ∑ i, X i j = 1
def good (X : Mat ℝ) := DS X ∧ DS (dual X)

lemma scaled_ds {A : Mat ℤ} (h : check A) : DS (scaled A) := by
  constructor
  · intro i j
    exact div_nonneg (by exact_mod_cast h.1 i j) (by norm_num)
  · intro i
    unfold scaled
    rw [← sum_div,← Int.cast_sum,eight,h.2.1 i]
    norm_num
  · intro j
    unfold scaled
    rw [← sum_div,← Int.cast_sum,eight,h.2.2 j]
    norm_num

theorem transform : dual (scaled M) = scaled D := by
  funext i j
  have e : (∑ a, ∑ b, H a i * H b j * M a b) = 8*D i j := by
    simp only [eight,transformCheck]
  have r := congrArg (fun z : ℤ => (z : ℝ)) e
  push_cast at r
  unfold dual scaled
  simp only [← mul_div_assoc,← sum_div]
  rw [r]
  ring

theorem feasible : good (scaled M) :=
  ⟨scaled_ds stochasticCheck.1,by rw [transform];exact scaled_ds stochasticCheck.2⟩

def mix (t : ℝ) (X Y : Mat ℝ) : Mat ℝ := fun i j => t*X i j+(1-t)*Y i j
lemma linear (t : ℝ) (X Y : Mat ℝ) :
    dual (mix t X Y) = mix t (dual X) (dual Y) := by
  funext i j
  unfold mix dual
  simp only [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
end
end Cube
