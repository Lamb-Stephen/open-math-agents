import Partition
import BoxBounds
namespace Relu
open Finset Matrix
noncomputable section
variable {m n r : ℕ}

def InBox (b : V m) (X : M m n) := ∀ j, Box b (fun i => X i j)

theorem extrema (U : M r m) (b : V m) (hb : ∀ i, 0 ≤ b i) (i : Fin r) (j : Fin n) :
    let R := {a : ℝ | ∃ X : M m n, InBox b X ∧ commutator U X i j = a}
    IsLeast R (-best (U i) b) ∧ IsGreatest R (loss (U i) b) := by
  obtain ⟨x,hx,a⟩ := range_lo (U i) b hb
  obtain ⟨y,hy,c⟩ := range_hi (U i) b hb
  refine ⟨⟨⟨Matrix.of (fun l _ => x l),fun _ => hx,?_⟩,?_⟩,
    ⟨⟨Matrix.of (fun l _ => y l),fun _ => hy,?_⟩,?_⟩⟩
  · rw [entry];exact a
  · rintro _ ⟨X,hX,rfl⟩
    rw [entry];exact (bounds _ (hX j)).1
  · rw [entry];exact c
  · rintro _ ⟨X,hX,rfl⟩
    rw [entry];exact (bounds _ (hX j)).2

def radius (u b : V m) := max (best u b) (loss u b)

theorem sharp (U : M r m) (b : V m) (hb : ∀ i, 0 ≤ b i) (i : Fin r) (j : Fin n) :
    IsGreatest {a : ℝ | ∃ X : M m n, InBox b X ∧ |commutator U X i j| = a}
      (radius (U i) b) := by
  obtain ⟨⟨⟨X,hX,e⟩,l⟩,⟨⟨Y,hY,f⟩,h⟩⟩ := extrema U b hb i j
  have pos : 0 ≤ loss (U i) b :=
    sum_nonneg (fun l _ => mul_nonneg (le_max_right _ _) (hb l))
  constructor
  · rcases le_total (best (U i) b) (loss (U i) b) with g|g
    · exact ⟨Y,hY,by rw [f,abs_of_nonneg pos,radius,max_eq_right g]⟩
    · exact ⟨X,hX,by rw [e,abs_neg,abs_of_nonneg (pos.trans g),radius,max_eq_left g]⟩
  · rintro a ⟨Z,hZ,rfl⟩
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (l ⟨Z,hZ,rfl⟩),
      (h ⟨Z,hZ,rfl⟩).trans (le_max_right _ _)⟩
end
end Relu
