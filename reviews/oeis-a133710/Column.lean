import Covers
import SplitCover
import Mathlib.Tactic.NormNum
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}

abbrev One := Option Blank
abbrev Two := Option One
abbrev Three := Option Two

theorem pick (m : ℕ) : covers m 3 = count Three Blank m := by
  exact to_count (Fintype.equivOfCardEq (by simp [Three,Two,One,Blank])) m

theorem no_labels (hm : 0 < m) : count Blank Blank m = 0 := by
  rw [base]
  apply Nat.choose_eq_zero_of_lt
  simp [Blank]
  omega

theorem one_label (m : ℕ) : count Blank One m = 1 := by
  rw [base]
  simp [One,Blank,Nat.add_comm 1]

theorem two_labels (m : ℕ) : count Blank Two m = (m+2).choose m := by
  rw [base]
  congr 1
  simp [Two,One,Blank]
  omega

theorem three_labels (m : ℕ) : count Blank Three m = (m+6).choose m := by
  rw [base]
  congr 1
  simp [Three,Two,One,Blank]
  omega

theorem formula (m : ℕ) (hm : 0 < m) :
    (covers m 3 : ℤ) = ((m+6).choose m : ℤ) - 6 * ((m+2).choose m : ℤ) + 11 := by
  rw [pick]
  have a := step Blank Blank m
  have b := step Blank One m
  have c := step Blank Two m
  have d := step One Blank m
  have e := step One One m
  have f := step Two Blank m
  have x : Fintype.card Blank = 0 := by simp [Blank]
  have y : Fintype.card One = 1 := by simp [One]
  have z : Fintype.card Two = 2 := by simp [Two]
  have p := no_labels hm
  have q := one_label m
  have r := two_labels m
  have s := three_labels m
  simp only [x,y,z] at a b c d e f
  simp only [Three,Two,One] at *
  omega
end
end Covers
