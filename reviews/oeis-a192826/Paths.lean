import Fold
import BinSum

namespace Cube
open Finset
open scoped symmDiff
variable {m : ℕ}

inductive Walk (x : V m) : V m → ℕ → Prop where
  | nil : Walk x x 0
  | step {y z n} (w : Walk x y n) (e : Adj y z) : Walk x z (n+1)

theorem short (x : V m) (s : V m) : Walk x (x ∆ s) s.card := by
  induction s using Finset.induction_on with
  | empty => rw [show x ∆ ∅ = x from symmDiff_bot x]; exact .nil
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    apply Walk.step ih
    rw [move_iff]
    right
    refine ⟨i,?_⟩
    rw [symmDiff_assoc]
    have e : insert i s = s ∆ {i} := by
      ext j
      simp only [mem_insert,mem_symmDiff,mem_singleton]
      by_cases h : j = i
      · subst j; simp [hi]
      · simp [h]
    rw [e]

theorem attain (x y : V m) : Walk x y (cost m (x ∆ y).card) := by
  have h := short x (x ∆ y)
  rw [cancel] at h
  have g := short x (x ∆ y)ᶜ
  rw [card_compl,Fintype.card_fin,← inv,← symmDiff_assoc,cancel,inv] at g
  have u := card_le_univ (x ∆ y)
  rw [Fintype.card_fin] at u
  unfold cost
  rcases le_total (x ∆ y).card (m+1-(x ∆ y).card) with l|l
  · rwa [min_eq_left l]
  rw [min_eq_right l,show m+1-(x ∆ y).card = m-(x ∆ y).card+1 by omega]
  exact g.step ((move_iff _ _).mpr (Or.inl (compl_compl y).symm))

theorem toggle (s : V m) (i : Fin m) :
    (s ∆ {i}).card ≤ s.card+1 := by
  have a : s ∆ {i} ⊆ insert i s := by
    intro j h
    simp only [mem_symmDiff,mem_singleton,mem_insert] at *
    tauto
  exact (card_le_card a).trans (card_insert_le _ _)

theorem lipschitz (x y z : V m) (e : Adj y z) :
    cost m (x ∆ z).card ≤ cost m (x ∆ y).card + 1 := by
  have c := card_le_univ (x ∆ y)
  rw [Fintype.card_fin] at c
  unfold cost
  rcases (move_iff _ _).mp e with rfl|⟨i,rfl⟩
  · rw [← inv,← symmDiff_assoc,inv,card_compl,Fintype.card_fin]
    omega
  · rw [← symmDiff_assoc]
    have a := toggle (x ∆ y) i
    have b := toggle (x ∆ y ∆ {i}) i
    rw [symmDiff_assoc,symmDiff_self,symmDiff_bot] at b
    omega

theorem minimal {x y : V m} {n : ℕ} (h : Walk x y n) :
    cost m (x ∆ y).card ≤ n := by
  induction h with
  | nil => simp [cost]
  | step w e ih => exact (lipschitz _ _ _ e).trans (Nat.succ_le_succ ih)

noncomputable def dist (x y : V m) : ℕ := by
  classical
  exact Nat.find (show ∃ n, Walk x y n from ⟨_,attain x y⟩)

theorem distance (x y : V m) : dist x y = cost m (x ∆ y).card := by
  classical
  unfold dist
  exact le_antisymm (Nat.find_min' _ (attain x y)) (minimal (Nat.find_spec _))

end Cube
