import Diagonals
import Root
namespace Rows
open PowerSeries
noncomputable section
lemma fourth (q : PS) (h : q=X+X*q+X*q^2) :
    X*F 4 = q^8+q^7+3*q^6+2*q^5+4*q^4+2*q^3+3*q^2+q := by
  have e0 := evolve q h 0
  have e1 := evolve q h 1
  have e2 := evolve q h 2
  have e3 := evolve q h 3
  have e4 := evolve q h 4
  rw [tailZero q h] at e4
  rw [e4] at e3
  rw [e3] at e2
  rw [e2] at e1
  rw [e1] at e0
  simp only [E,seed,map_one,map_ofNat,show F 0 = 0 by rfl] at e0 e1 e2 e3
  linear_combination e3 + q*e2 + q^2*e1 + q^3*e0

def G := X^7*H

set_option maxHeartbeats 1600000 in
theorem formula : ∃ S : PS, constantCoeff S = 1 ∧ S^2 = 1-2*X-3*X^2 ∧
    2*G = 1-6*X+10*X^2-9*X^4+2*X^5+(-1+5*X-7*X^2+X^3+2*X^4)*S := by
  obtain ⟨q,h⟩ := smallRoot
  refine ⟨1-X-2*X*q,by simp,?_,?_⟩
  · linear_combination -4*X*h
  · apply mul_left_cancel₀ (show (1-X:PS) ≠ 0 by
      intro e; have := congrArg constantCoeff e; simp at this)
    unfold G
    linear_combination 2*X^7*cumulative + 2*X^8*fourth q h +
      (-2*q^6*X^7 - 2*q^5*X^6 + q^4*(-4*X^7 + 2*X^6 - 2*X^5) +
      q^3*(-4*X^6 + 4*X^5 - 2*X^4) + q^2*(-4*X^7 + 2*X^6 - 6*X^5 + 6*X^4 - 2*X^3) +
      q*(-2*X^6 + 4*X^5 - 10*X^4 + 8*X^3 - 2*X^2) -
      2*X^7 + 8*X^4 - 16*X^3 + 10*X^2 - 2*X)*h
end
end Rows
