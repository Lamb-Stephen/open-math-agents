import Extreme
namespace Cube
open Finset
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Big (J : Type) := (I × J) → (I × J) → ℝ

structure Orth (W : J → J → ℝ) (o : J) : Prop where
  unit : ∀ a, W a o = 1
  rows : ∀ a b, (∑ p, W a p*W b p) = if a=b then (Fintype.card J:ℝ) else (0:ℝ)
  cols : ∀ p q, (∑ a, W a p*W a q) = if p=q then (Fintype.card J:ℝ) else (0:ℝ)

structure BDS (X : Big J) : Prop where
  nn : ∀ i j, 0 ≤ X i j
  rows : ∀ i, ∑ j, X i j = 1
  cols : ∀ j, ∑ i, X i j = 1

def block (Y : Mat ℝ) : Big J := fun i j => if i.2=j.2 then Y i.1 j.1 else 0
def slice (X : Big J) (a b : J) : Mat ℝ := fun i j => X (i,a) (j,b)
def bd (W : J → J → ℝ) (X : Big J) : Big J :=
  fun i j => (∑ a, ∑ b, W a i.2 * W b j.2 * dual (slice X a b) i.1 j.1) / Fintype.card J
def BG (W : J → J → ℝ) (X : Big J) := BDS X ∧ BDS (bd W X)

lemma block_ds {Y : Mat ℝ} (h : DS Y) : BDS (block Y : Big J) := by
  constructor
  · intro i j;unfold block;split
    · exact h.nn _ _
    · exact le_rfl
  · rintro ⟨i,p⟩
    simp [Fintype.sum_prod_type,block,h.rows]
  · rintro ⟨j,q⟩
    simp [Fintype.sum_prod_type,block,h.cols]

def diagOnly (X : Big J) := ∀ i j a b, a ≠ b → X (i,a) (j,b) = 0

omit [DecidableEq J] in
lemma slice_ds {X : Big J} (x : BDS X) (h : diagOnly X) (a : J) :
    DS (slice X a a) := by
  constructor
  · intro i j; exact x.nn _ _
  · intro i
    have r := x.rows (i,a)
    rw [Fintype.sum_prod_type] at r
    rw [← r]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single a (fun b _ ne => h i j a b ne.symm) (by simp)]
    rfl
  · intro j
    have r := x.cols (j,a)
    rw [Fintype.sum_prod_type] at r
    rw [← r]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single a (fun b _ ne => h i j b a ne) (by simp)]
    rfl
end
end Cube
