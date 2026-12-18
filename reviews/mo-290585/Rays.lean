import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Closing
open Matrix
abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {n : ℕ}

def test (v w : V n) := ∀ x : V n, 0 ≤ (v ⬝ᵥ x) * (w ⬝ᵥ x)

theorem ray (v w : V n) :
    test v w ↔ v = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ w = t • v := by
  constructor
  · intro h
    by_cases hz : v = 0
    · exact .inl hz
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! z
      exact hz (funext z)
    right
    refine ⟨w i/v i,?_,?_⟩
    · have a := h (Pi.single i 1)
      rw [dotProduct_single,dotProduct_single,mul_one,mul_one,mul_comm] at a
      have e : w i / v i = (w i * v i) / (v i)^2 := by field_simp
      rw [e]
      exact div_nonneg a (sq_nonneg _)
    ext j
    rw [Pi.smul_apply,smul_eq_mul]
    let d := v i*w j - v j*w i
    have z : d = 0 := by
      by_contra hd
      let x : V n := Pi.single i ((w j+v j)/d) + Pi.single j ((-w i-v i)/d)
      have a : v ⬝ᵥ x = 1 := by
        unfold x;rw [dotProduct_add,dotProduct_single,dotProduct_single]
        field_simp
        unfold d;ring
      have b : w ⬝ᵥ x = -1 := by
        unfold x;rw [dotProduct_add,dotProduct_single,dotProduct_single]
        field_simp
        unfold d;ring
      have u := h x
      rw [a,b] at u
      norm_num at u
    unfold d at z
    field_simp
    linarith
  · rintro (rfl | ⟨t,ht,rfl⟩) x
    · simp
    · rw [smul_dotProduct,smul_eq_mul,mul_left_comm]
      exact mul_nonneg ht (mul_self_nonneg _)
end Closing
