import Cube
import Mathlib.RingTheory.PowerSeries.Basic
namespace MinMat
open PowerSeries
noncomputable section

/-- Jeffery's indexing starts at zero for the one by one matrix. -/
def a (k : ℕ) : ℚ := ((M (k+1))⁻¹ ^ 3).trace

theorem first : a 0 = 1 := by
  unfold a
  rw [inverse,Matrix.trace]
  simp [pow_succ,Matrix.mul_apply,D,d]

theorem tail (k : ℕ) : a (k+1) = 20 * (k : ℚ) + 18 := by
  unfold a
  rw [total _ (by omega)]
  push_cast
  ring

theorem main :
    (mk a * (1-X)^2 = 1 + 16*X + 3*X^2) ∧
    (∀ k : ℕ, 3 ≤ k → a k = 2*a (k-1) - a (k-2)) ∧
    a 2 ≠ 2*a 1 - a 0 := by
  refine ⟨?_,?_,by rw [tail 1,tail 0,first];norm_num⟩
  · ext (_|_|_|n) <;>
      simp [sq,mul_sub,← mul_assoc,coeff_succ_mul_X,← map_ofNat C,tail,first] <;> ring
  · intro k hk
    obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3,by omega⟩
    change a (n+2+1) = 2*a (n+1+1) - a (n+1)
    rw [tail,tail,tail]
    push_cast
    ring
end
end MinMat
#print axioms MinMat.inverse
#print axioms MinMat.cube
#print axioms MinMat.total
#print axioms MinMat.main
