import Kernel
namespace Damping
open MeasureTheory Set Real
variable {k L t T B : ℝ} {p : ℝ → ℝ}

lemma monotone (hk : 0 < k) : Monotone (J k) := by
  intro a b h
  apply div_le_div_of_nonneg_right _ hk.le
  exact sub_le_sub_left (exp_le_exp.mpr (by nlinarith)) _

lemma nonneg (k : ℝ) (ht : 0 ≤ t) (h : ∀ u ∈ Icc 0 t, 0 ≤ p u) : 0 ≤ K k p t :=
  intervalIntegral.integral_nonneg ht (fun u hu => mul_nonneg (exp_pos _).le (h u hu))

lemma high (hk : 0 < k) (ht : 0 ≤ t) (hp : ContinuousOn p (Icc 0 t))
    (h : ∀ u ∈ Icc 0 t, p u ≤ B) : K k p t ≤ J k t * B := by
  rw [← kernel hk t t B,sub_self]
  have hc : Continuous (fun u => exp (-(k*(t-u)))) := by fun_prop
  apply intervalIntegral.integral_mono_on ht
    ((hc.continuousOn.mul hp).intervalIntegrable_of_Icc ht)
    ((hc.mul continuous_const).intervalIntegrable _ _)
  intro u hu
  exact mul_le_mul_of_nonneg_left (h u hu) (exp_pos _).le

lemma low (hk : 0 < k) (hl : 0 ≤ L) (ht : L ≤ t) (hp : ContinuousOn p (Icc 0 t))
    (hn : ∀ u ∈ Icc 0 t, 0 ≤ p u) (h : ∀ u ∈ Icc (t-L) t, B ≤ p u) :
    J k L * B ≤ K k p t := by
  have a : 0 ≤ t-L := by linarith
  have b : t-L ≤ t := by linarith
  have hc : Continuous (fun u => exp (-(k*(t-u)))) := by fun_prop
  have hc' : ContinuousOn (fun u => exp (-(k*(t-u))) * p u) (Icc 0 t) := hc.continuousOn.mul hp
  have h1 := (hc'.mono (Icc_subset_Icc_right b)).intervalIntegrable_of_Icc a (μ := volume)
  have h2 := (hc'.mono (Icc_subset_Icc_left a)).intervalIntegrable_of_Icc b (μ := volume)
  rw [K,← intervalIntegral.integral_add_adjacent_intervals h1 h2,← kernel hk t L B]
  apply le_add_of_nonneg_of_le
  · exact intervalIntegral.integral_nonneg a (fun u hu =>
      mul_nonneg (exp_pos _).le (hn u ⟨hu.1,hu.2.trans b⟩))
  · apply intervalIntegral.integral_mono_on b ((hc.mul continuous_const).intervalIntegrable _ _) h2
    intro u hu
    exact mul_le_mul_of_nonneg_left (h u hu) (exp_pos _).le
end Damping
