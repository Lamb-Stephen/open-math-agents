import Moment
import Total
namespace Anti
open PowerSeries
noncomputable section

def B : PS := 1-X+4*X*H
def R : PS := (1-3*X)*B

lemma root : R^2 = 1-10*X^2+9*X^4 := by
  have e : R = 1+3*X^2-8*X^2*F 0 := by
    unfold R B
    linear_combination 4*X*total
  rw [e]
  linear_combination 16*X^2*quad

lemma normalized : constantCoeff R = 1 := by simp [R,B]

lemma ode :
    derivative ℚ B * (2 - 20*X^2 + 18*X^4) -
    B*(6 - 2*X - 6*X^2 + 18*X^3) = 0 := by
  have r := root
  unfold R at r
  have d := congrArg (derivative ℚ) r
  simp [sq, Derivation.leibniz, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  apply mul_left_cancel₀ (show (1-3*X : PS) ≠ 0 by
    intro e; have := congrArg constantCoeff e; simp at this)
  linear_combination (1-3*X)*B*d + (6*B-2*(1-3*X)*derivative ℚ B)*r
end
end Anti
