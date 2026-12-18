import Spectrum
import Mathlib.Analysis.InnerProductSpace.Basic
namespace Sampling
open Finset
noncomputable section

def variation (N : ℕ) (c : ℕ → ℂ) :=
  ‖c 0 - c (N-1)‖ + ∑ j ∈ range (N-1), ‖c (j+1)-c j‖

lemma summation (m : ℕ) (c : ℕ → ℂ) (z : ℂ) (hz : z^(m+1) = 1) :
    (1-z)*transform (m+1) c z =
      (c 0-c m) + ∑ j ∈ range m, (c (j+1)-c j)*z^(j+1) := by
  unfold transform
  rw [sub_mul,one_mul,sum_range_succ' (fun j => c j*z^j)]
  have u : z*(∑ j ∈ range m, c (j+1)*z^(j+1)) + z*(c 0*z^0) =
      (∑ j ∈ range m, c j*z^(j+1)) + c m := by
    rw [← mul_add, ← sum_range_succ' (fun j => c j*z^j),sum_range_succ,mul_add,mul_sum]
    congr 1
    · apply sum_congr rfl;intro j _;rw [pow_succ];ring
    · rw [show z*(c m*z^m)=c m*z^(m+1) by rw [pow_succ];ring,hz,mul_one]
  rw [mul_add,u]
  simp only [sub_mul,sum_sub_distrib,pow_zero]
  ring

lemma diff_bound {N : ℕ} (hn : 0<N) (c : ℕ → ℂ) (z : ℂ) (hz : z^N = 1) :
    ‖1-z‖*‖transform N c z‖ ≤ variation N c := by
  have zn := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
  cases N with
  | zero => omega
  | succ m =>
    rw [← norm_mul,summation m c z hz]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (by simp [zn])

lemma small {n : ℕ} (hn : 0<n) (c : ℕ → ℂ) (z : ℂ) (hz : z^(2*n) = 1) :
    min ‖transform (2*n) c z‖ ‖transform (2*n) c (-z)‖ ≤ variation (2*n) c / Real.sqrt 2 := by
  have hn' : 0 < 2*n := by omega
  have zn := Complex.norm_eq_one_of_pow_eq_one hz hn'.ne'
  have neg : (-z)^(2*n)=1 := by rw [pow_mul,neg_sq,← pow_mul,hz]
  have p := parallelogram_law_with_norm ℂ 1 z
  rw [norm_one,zn] at p
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have b : 0 < Real.sqrt 2 := by positivity
  apply (le_div_iff₀ b).mpr
  rw [mul_comm]
  by_cases h : Real.sqrt 2 ≤ ‖1-z‖
  · exact le_trans (mul_le_mul h (min_le_left _ _) (le_min (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) (diff_bound hn' c z hz)
  · have r : Real.sqrt 2 ≤ ‖1- -z‖ := by
      rw [sub_neg_eq_add]
      nlinarith [norm_nonneg ((1:ℂ)+z),norm_nonneg ((1:ℂ)-z)]
    exact le_trans (mul_le_mul r (min_le_right _ _) (le_min (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) (diff_bound hn' c (-z) neg)
end
end Sampling
