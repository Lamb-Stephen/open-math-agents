import Low
namespace Simsun
open Real

theorem lower (p : ℕ) (hp : 1 < (p:ℝ)) (hl : 4 ≤ log p) :
    (scale p / (2 * exp 7))^p ≤ (A p:ℝ) := by
  obtain ⟨k,hu,hk,h⟩ := pick p hp hl
  have up : 0 < u p := div_pos (by linarith) (by linarith)
  rw [div_pow,div_le_iff₀ (by positivity),scale,mul_pow,← pow_mul]
  calc
    _ ≤ (k:ℝ)^(2*p)*(p:ℝ)^p := by gcongr
    _ ≤ _ := compare p k hk
    _ ≤ exp 6 ^ p * (2*exp 1)^p * A p := by gcongr
    _ = _ := by
      rw [← mul_pow,show exp 6 * (2*exp 1) = 2*exp 7 by
        rw [mul_left_comm, ← exp_add];norm_num,mul_comm]

theorem bounds (p : ℕ) (hp : 1 < (p:ℝ)) (hl : 4 ≤ log p) :
    (scale p / (2 * exp 7))^p ≤ (A p:ℝ) ∧ (A p:ℝ) ≤ (128 * scale p)^p :=
  ⟨lower p hp hl,upper p hp⟩
end Simsun
