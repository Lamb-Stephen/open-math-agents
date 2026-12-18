import FineSpectrum
import Variation
namespace Sampling
open Finset
noncomputable section

lemma pair (A B : ℂ) :
    |max ‖A‖ ‖B‖ - ‖A-B‖| ≤ min ‖A‖ ‖B‖ := by
  have u := norm_sub_le A B
  have v := norm_sub_norm_le A B
  have w := norm_sub_norm_le B A
  rw [norm_sub_rev B A] at w
  rcases le_total ‖A‖ ‖B‖ with h|h
  · rw [max_eq_right h,min_eq_left h,abs_le]
    constructor <;> linarith
  · rw [max_eq_left h,min_eq_right h,abs_le]
    constructor <;> linarith

lemma paired {n : ℕ} (hn : 0<n) (c : ℕ → ℂ) (ζ : ℂ) (hz : ζ^(2*n) = 1)
    (e : Equiv.Perm (Fin n)) (k : Fin (n+n)) :
    |arranged n c ζ e k - padded (original n c ζ ∘ e) k| ≤ variation (2*n) c / Real.sqrt 2 := by
  have root (i : Fin n) : (ζ^i.val)^(2*n) = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  refine Fin.addCases ?_ ?_ k
  · intro i
    rw [arranged,Fin.append_left,padded,Fin.append_left,Function.comp_apply]
    let z := ζ^(e i).val
    have u : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (root (e i)) (by omega)
    have r : ‖transform (2*n) c z - transform (2*n) c (-z)‖ =
        2*original n c ζ (e i) := by
      rw [split_transform,split_neg,show ∀ a b : ℂ, a+b-(a-b)=2*b by intros;ring,
        norm_mul,norm_mul,u,one_mul]
      norm_num [original,z]
      rfl
    rw [← r]
    exact (pair _ _).trans (small hn c z (root (e i)))
  · intro i
    rw [arranged,Fin.append_right,padded,Fin.append_right,sub_zero,left,right,
      abs_of_nonneg (le_min (norm_nonneg _) (norm_nonneg _))]
    exact small hn c _ (root (e i))
end
end Sampling
