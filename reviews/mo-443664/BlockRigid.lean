import BlockDual
namespace Cube
open Finset
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
variable {W : J → J → ℝ} {o : J} {X Y : Big J}

lemma annihilate (w : Orth W o) (f : J → ℝ) (h : ∀ p, ∑ b, W b p*f b = 0)
    (a : J) : f a = 0 := by
  have z : (∑ p, W a p * ∑ b, W b p*f b) = 0 := by simp [h]
  simp only [mul_sum,← mul_assoc] at z
  rw [sum_comm] at z
  simp only [← sum_mul,w.rows,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at z
  exact (mul_eq_zero.mp z).resolve_left (cardPos o)

lemma block_rigid (w : Orth W o) (x : BDS X)
    (p : ∀ i j, (block (scaled M) : Big J) i j = 0 → X i j = 0)
    (q : ∀ i j, (block (scaled D) : Big J) i j = 0 → bd W X i j = 0) :
    X = block (scaled M) := by
  have dx : diagOnly X := fun i j a b ne => p _ _ (by simp [block,ne])
  have s (a : J) : slice X a a = scaled M := by
    apply rigid (slice_ds x dx a)
    · intro i j hij
      exact p (i,a) (j,a) (by simp [block,scaled,hij])
    · intro i j hij
      refine annihilate w (fun b => dual (slice X b b) i j) ?_ a
      intro r
      have u := q (i,r) (j,o) (by simp [block,scaled,hij])
      rw [diag_eval dx] at u
      simp only [w.unit,mul_one,div_eq_zero_iff,cardPos o,or_false] at u
      exact u
  funext ⟨i,a⟩ ⟨j,b⟩
  by_cases e : a=b
  · subst b
    simpa [block,slice] using congrFun (congrFun (s a) i) j
  · simp [block,e,dx i j a b e]
end
end Cube
