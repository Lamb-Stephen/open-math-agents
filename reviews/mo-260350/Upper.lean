import Arc
namespace Ratios
open ZMod Finset Real

theorem upper (p k : ℕ) (hp : p.Prime) (hp' : 2 < p) (hk : p/2 ≤ k)
    (S : Finset (ZMod p)) (hz : 0 ∉ S) (hc : 3*√p+4 < (S.card:ℝ)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y = (j:ZMod p)*x := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! bad
  have hi (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : x ≠ y) :
      p/2 < (y*x⁻¹).val := by
    by_contra! h
    have a : x ≠ 0 := fun e => hz (e ▸ hx)
    have b : y ≠ 0 := fun e => hz (e ▸ hy)
    have v : 0 < (y*x⁻¹).val := Nat.pos_of_ne_zero
      (fun e => (mul_ne_zero b (inv_ne_zero a)) (by rw [← ZMod.natCast_zmod_val (y*x⁻¹),e];simp))
    apply bad x hx y hy ne (y*x⁻¹).val v (h.trans hk)
    rw [ZMod.natCast_zmod_val, mul_assoc,inv_mul_cancel₀ a,mul_one]
  have sumlo (x) (hx : x ∈ S) :
      (S.card:ℝ)-4 ≤ ∑ y ∈ S, score (y*x⁻¹) := by
    calc
      _ = ∑ y ∈ S, ((1:ℝ) - if x=y then 4 else 0) := by
        rw [sum_sub_distrib];simp [hx]
      _ ≤ _ := by
        apply sum_le_sum
        intro y hy
        split
        · linarith [scoreLow (y*x⁻¹)]
        · next ne => rw [sub_zero];exact scoreHigh _ (hi x hx y hy ne)
  have h := estimate S (S.image fun x => x⁻¹)
    (card_image_of_injective _ inv_injective) hp'
  rw [sum_image inv_injective.injOn] at h
  have d := (sum_le_sum sumlo).trans h
  rw [sum_const,nsmul_eq_mul] at d
  have u : 0 < (S.card:ℝ) := by linarith [Real.sqrt_nonneg (p:ℝ)]
  linarith only [d,mul_lt_mul_of_pos_left hc u]
end Ratios
