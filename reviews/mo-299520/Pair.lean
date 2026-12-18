import Window
namespace Damping
open MeasureTheory Set Real
variable {k L t T B : ℝ} {p : ℝ → ℝ}

lemma pairHigh (hk : 0 < k) (ht : 0 ≤ t) (hp : ContinuousOn p (Icc 0 t))
    (hn : ∀ u ∈ Icc 0 t, 0 ≤ p u) (hb : 0 ≤ B) (h : ∀ u ∈ Icc 0 t, p u ≤ B) :
    I k p t ≤ (J k t * B)^2 := by
  rw [show (J k t * B)^2 = J k t * (B * (J k t * B)) by ring]
  apply high hk ht (hp.mul (cont k ht hp))
  intro u hu
  have e : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hu.2
  apply mul_le_mul (h u hu) _ (nonneg k hu.1 (fun s hs => hn s (e hs))) hb
  exact (high hk hu.1 (hp.mono e) (fun s hs => h s (e hs))).trans
    (mul_le_mul_of_nonneg_right (monotone hk hu.2) hb)

lemma pairLow (hk : 0 < k) (hl : 0 ≤ L) (ht : 2*L ≤ t)
    (hp : ContinuousOn p (Icc 0 t)) (hn : ∀ u ∈ Icc 0 t, 0 ≤ p u)
    (hb : 0 ≤ B) (h : ∀ u ∈ Icc (t-2*L) t, B ≤ p u) :
    (J k L * B)^2 ≤ I k p t := by
  have ht0 : 0 ≤ t := by linarith
  rw [show (J k L * B)^2 = J k L * (B * (J k L * B)) by ring]
  apply low hk hl (by linarith : L ≤ t) (hp.mul (cont k ht0 hp))
  · intro u hu
    exact mul_nonneg (hn _ hu) (nonneg k hu.1 (fun s hs => hn _ ⟨hs.1,hs.2.trans hu.2⟩))
  intro u hu
  have e : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hu.2
  have z : t-L ≤ u := hu.1
  apply mul_le_mul (h u ⟨by linarith,hu.2⟩) _ (mul_nonneg (pos hk hl) hb) (hn u (e ⟨by linarith,le_rfl⟩))
  apply low hk hl (by linarith) (hp.mono e) (fun s hs => hn s (e hs))
  intro s hs
  exact h s ⟨by linarith [hs.1],hs.2.trans hu.2⟩
end Damping
