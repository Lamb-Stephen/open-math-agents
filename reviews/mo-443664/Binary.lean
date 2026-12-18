import Blocks
import Mathlib.Data.Fintype.Card
namespace Cube
open Finset
noncomputable section
abbrev Bits (d : ℕ) := Fin d → Bool
def sign (a p : Bool) : ℝ := if a && p then -1 else 1
def Wb {d : ℕ} (a p : Bits d) := ∏ i, sign (a i) (p i)
lemma sign_orth (a b : Bool) : (∑ p, sign a p * sign b p) = if a=b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sign,Fintype.sum_bool]

lemma rows {d : ℕ} (a b : Bits d) :
    (∑ p, Wb a p * Wb b p) = if a=b then (Fintype.card (Bits d) : ℝ) else 0 := by
  unfold Wb
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin d) (p : Bool) => sign (a i) p * sign (b i) p)]
  simp only [sign_orth]
  split
  · next h => simp [h,Bits,Fintype.card_fun]
  · next h =>
      obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by by_contra! t; exact h (funext t)
      exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem binary (d : ℕ) : Orth (Wb (d:=d)) (fun _ => false) := by
  refine ⟨fun a => by simp [Wb,sign],rows,?_⟩
  intro p q
  have symm (a b : Bits d) : Wb a b = Wb b a := by
    apply prod_congr rfl
    intro i _
    simp [sign,Bool.and_comm]
  simp_rw [fun a => symm a p,fun a => symm a q]
  exact rows p q
end
end Cube
