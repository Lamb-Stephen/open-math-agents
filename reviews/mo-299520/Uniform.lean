import Barrier
namespace Damping
open Set Real
variable {k T B A C : ℝ} {p a : ℝ → ℝ}

theorem uniform (hk : 0 < k) (hc : 0 < C) (hb : 0 < B)
    (hp : ContinuousOn p (Icc 0 T)) (hn : ∀ u ∈ Icc 0 T, 0 ≤ p u)
    (hi : ∀ u ∈ Icc 0 T, p u ≤ a u + C * I k p u)
    (ha : ∀ u ∈ Icc 0 T, a u ≤ A)
    (h : A + C * (B/k)^2 ≤ B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    p t < B ∧ p t ≤ a t + C * (J k t * B)^2 := by
  have lt : J k T * B < B/k := by
    simpa only [div_mul_eq_mul_div,one_mul] using mul_lt_mul_of_pos_right (small hk T) hb
  have g := pow_lt_pow_left₀ lt (mul_nonneg (pos hk (ht.1.trans ht.2)) hb.le)
    (by decide : (2:ℕ) ≠ 0)
  have f := barrier hk hc hb hp hn hi ha
    ((add_lt_add_right (mul_lt_mul_of_pos_left g hc) A).trans_le h)
  refine ⟨f t ht,(hi t ht).trans ?_⟩
  have e : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pairHigh hk ht.1 (hp.mono e) (fun s hs => hn s (e hs)) hb.le
      (fun s hs => (f s (e hs)).le)) hc.le)

theorem critical (hk : 0 < k) (hc : 0 < C) (hb : 0 < A)
    (hp : ContinuousOn p (Icc 0 T)) (hn : ∀ u ∈ Icc 0 T, 0 ≤ p u)
    (hi : ∀ u ∈ Icc 0 T, p u ≤ a u + C * I k p u)
    (ha : ∀ u ∈ Icc 0 T, a u ≤ A)
    (h : 4*C*A ≤ k^2) (t : ℝ) (ht : t ∈ Icc 0 T) : p t < 2*A := by
  have v : A + C * (2*A/k)^2 ≤ 2*A := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hb.le]
  exact (uniform hk hc (by positivity) hp hn hi ha v t ht).1
end Damping
