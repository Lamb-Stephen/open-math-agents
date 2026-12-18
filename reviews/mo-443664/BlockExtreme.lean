import BlockRigid
namespace Cube
open Finset
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
variable {W : J → J → ℝ} {o : J} {X Y : Big J}

def BE (W : J → J → ℝ) (Z : Big J) := BG W Z ∧
  ∀ (X Y : Big J) (t : ℝ), 0<t → t<1 → BG W X → BG W Y →
    bm t X Y = Z → X = Z ∧ Y = Z

omit [DecidableEq J] in
lemma bsupport {Z : Big J} {t : ℝ} (ht : 0<t) (hu : t<1) (x : BDS X) (y : BDS Y)
    (h : bm t X Y = Z) (i j : I × J) (z : Z i j = 0) : X i j = 0 := by
  have u := congrFun (congrFun h i) j
  rw [z] at u
  unfold bm at u
  have a := mul_nonneg (sub_nonneg.mpr hu.le) (y.nn i j)
  by_contra b
  have := mul_pos ht (lt_of_le_of_ne (x.nn i j) (Ne.symm b))
  linarith

lemma bsingle (w : Orth W o) {t : ℝ} (ht : 0<t) (hu : t<1) (x : BG W X) (y : BG W Y)
    (h : bm t X Y = block (scaled M)) : X = block (scaled M) :=
  block_rigid w x.1 (bsupport ht hu x.1 y.1 h) (bsupport ht hu x.2 y.2
    (by rw [← blin,h,block_dual w,transform]))

theorem product (w : Orth W o) : BE W (block (scaled M)) := by
  refine ⟨⟨block_ds feasible.1,by rw [block_dual w]; exact block_ds feasible.2⟩,?_⟩
  intro X Y t ht hu x y h
  refine ⟨bsingle w ht hu x y h, bsingle w (t:=1-t) (by linarith) (by linarith) y x ?_⟩
  rw [← h]
  funext i j
  unfold bm
  ring
end
end Cube
