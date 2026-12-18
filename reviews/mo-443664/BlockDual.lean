import Blocks
namespace Cube
open Finset
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
variable {W : J → J → ℝ} {o : J} {X Y : Big J}

lemma cardPos (o : J) : (Fintype.card J : ℝ) ≠ 0 := by
  haveI : Nonempty J := ⟨o⟩
  positivity

omit [DecidableEq J] in
lemma diag_eval (h : diagOnly X) (i j : I) (p q : J) :
    bd W X (i,p) (j,q) =
      (∑ a, W a p * W a q * dual (slice X a a) i j) / Fintype.card J := by
  unfold bd
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · intro b _ ne
    simp [dual,slice,h _ _ a b ne.symm]
  · simp

lemma block_dual (w : Orth W o) (Z : Mat ℝ) : bd W (block Z) = block (dual Z) := by
  funext ⟨i,p⟩ ⟨j,q⟩
  have h : diagOnly (block Z : Big J) := fun i j a b ne => by simp [block,ne]
  have e (a : J) : slice (block Z) a a = Z := by funext i j;simp [slice,block]
  rw [diag_eval h]
  simp only [e,← sum_mul,w.cols,block]
  split
  · exact mul_div_cancel_left₀ _ (cardPos o)
  · simp

def bm (t : ℝ) (X Y : Big J) : Big J := fun i j => t*X i j+(1-t)*Y i j
omit [DecidableEq J] in
lemma blin (t : ℝ) (X Y : Big J) : bd W (bm t X Y) = bm t (bd W X) (bd W Y) := by
  have h (a b : J) : slice (bm t X Y) a b = mix t (slice X a b) (slice Y a b) := rfl
  funext i j
  unfold bd
  conv_rhs => unfold bm
  simp only [h,linear,mix,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring
end
end Cube
