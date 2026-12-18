import BlockDual
namespace Cube
open Finset
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
variable {W : J → J → ℝ} {o : J} {X Y : Big J}

def character (W : J → J → ℝ) (u v : I × J) := (H u.1 v.1 : ℝ)*W u.2 v.2

omit [DecidableEq J] in
theorem formula (W : J → J → ℝ) (X : Big J) (i j : I × J) :
    bd W X i j =
    (∑ u, ∑ v, character W u i * X u v * character W v j)/Fintype.card (I × J) := by
  simp only [bd,dual,slice,Fintype.sum_prod_type,character,Fintype.card_prod,I,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,← sum_div,div_div]
  congr 1
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro v _
  ring
end
end Cube
