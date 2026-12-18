import Pair
-- First-crossing step adapted from PR 59473 by @marcusbuffett (Apache-2.0).
-- Use an arbitrary barrier B and the actual damped kernel mass.
namespace Damping
open MeasureTheory Set Real
variable {k T B A C : ℝ} {p a : ℝ → ℝ}

theorem barrier (hk : 0 < k) (hc : 0 < C) (hb : 0 < B)
    (hp : ContinuousOn p (Icc 0 T)) (hn : ∀ u ∈ Icc 0 T, 0 ≤ p u)
    (hi : ∀ u ∈ Icc 0 T, p u ≤ a u + C * I k p u)
    (ha : ∀ u ∈ Icc 0 T, a u ≤ A)
    (h : A + C * (J k T * B)^2 < B) (t : ℝ) (ht : t ∈ Icc 0 T) : p t < B := by
  by_contra! hbig
  have hT := ht.1.trans ht.2
  have h₀ : p 0 ≤ A := (by simpa [I,K] using hi 0 ⟨le_rfl,hT⟩ : p 0 ≤ a 0).trans
    (ha 0 ⟨le_rfl,hT⟩)
  have hAB : A < B := by nlinarith [mul_nonneg hc.le (sq_nonneg (J k T * B))]
  let L := Icc (0 : ℝ) t ∩ p ⁻¹' {B}
  have hLclosed : IsClosed L :=
    (hp.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hLcompact : IsCompact L := isCompact_Icc.of_isClosed_subset hLclosed inter_subset_left
  have hLne : L.Nonempty := by
    obtain ⟨r, hr, hpr⟩ := intermediate_value_Icc ht.1
      (hp.mono (Icc_subset_Icc_right ht.2))
      (show B ∈ Icc (p 0) (p t) from ⟨by linarith, hbig⟩)
    exact ⟨r, hr, hpr⟩
  obtain ⟨r, hr, hmin⟩ := hLcompact.exists_isMinOn hLne continuousOn_id
  have hrp : p r = B := hr.2
  have hrt : r ∈ Icc 0 T := ⟨hr.1.1, hr.1.2.trans ht.2⟩
  have hpre : ∀ u ∈ Icc 0 r, p u ≤ B := by
    intro u hu
    by_contra! hup
    have hur : u < r := lt_of_le_of_ne hu.2 (fun h => by rw [h, hrp] at hup; exact lt_irrefl _ hup)
    obtain ⟨v, hv, hpv⟩ := intermediate_value_Icc hu.1
      (hp.mono (Icc_subset_Icc_right (hu.2.trans hrt.2)))
      (show B ∈ Icc (p 0) (p u) from ⟨by linarith, hup.le⟩)
    have hvL : v ∈ L := ⟨⟨hv.1, hv.2.trans (hu.2.trans hr.1.2)⟩, hpv⟩
    exact (not_lt_of_ge (hmin hvL)) (hv.2.trans_lt hur)
  have e : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hrt.2
  have g := pairHigh hk hrt.1 (hp.mono e) (fun u hu => hn u (e hu)) hb.le hpre
  have b := g.trans (pow_le_pow_left₀ (mul_nonneg (pos hk hrt.1) hb.le)
    (mul_le_mul_of_nonneg_right (monotone hk hrt.2) hb.le) 2)
  linarith [hi r hrt,ha r hrt,mul_le_mul_of_nonneg_left b hc.le]
end Damping
