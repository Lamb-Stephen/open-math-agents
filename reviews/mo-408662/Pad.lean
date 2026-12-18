import Levels
namespace Sampling
open Finset
variable {n : ℕ}

lemma fixed {m : ℕ} {s : Fin m → ℝ} (h : Antitone s) : desc s = s := by
  have a : perm s = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr
    (fun _ _ q => neg_le_neg (h q))
  simp [desc,a]

lemma pad_sorted {s : Fin n → ℝ} (h : Antitone s) (p : ∀ i, 0 ≤ s i) :
    desc (padded s) = padded s := by
  apply fixed
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b u
      rw [padded,Fin.append_left,Fin.append_left]
      exact mul_le_mul_of_nonneg_left (h (show a ≤ b from u)) (by norm_num)
    · intro b u
      rw [padded,Fin.append_left,Fin.append_right]
      exact mul_nonneg (by norm_num) (p a)
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b u
      have : n+a.val ≤ b.val := u
      omega
    · intro b u
      rw [padded,Fin.append_right,Fin.append_right]
end Sampling
