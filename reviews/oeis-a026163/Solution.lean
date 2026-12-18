import Series
import Mathlib.RingTheory.PowerSeries.Derivative
namespace Rows
open PowerSeries
noncomputable section

lemma readA (n : ℕ) : a n = coeff (n+7) G := by
  simp [G,H,coeff_X_pow_mul']

/- Differential elimination and coefficient extraction adapted from
lefttosolve2/open-math-agents proofs/oeis-a026163.lean (#37714, caa1982),
Apache-2.0. Modified to use the actual sum from Rows and formula from Series. -/
set_option maxHeartbeats 2400000 in
theorem recurrence (n : ℕ) (hn : 5 ≤ n) :
    (-3 * (n : ℚ) ^ 2 + 10 * (n : ℚ) + 217) * a n
      + (-3 * (n : ℚ) ^ 2 - 105 * (n : ℚ) - 228) * a (n - 1)
      + (64 * (n : ℚ) ^ 2 + 54 * (n : ℚ) - 918) * a (n - 2)
      + (-47 * (n : ℚ) ^ 2 + 286 * (n : ℚ) - 204) * a (n - 3)
      + (-111 * (n : ℚ) ^ 2 + 375 * (n : ℚ) - 306) * a (n - 4) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : PS) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  obtain ⟨S,_,hS,hG⟩ := formula
  simp only [readA]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X^2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-4 + 28*X - 56*X^2 + 84*X^4 - 28*X^5 - 24*X^6)*derivative ℚ G + (-24 + 104*X - 32*X^2 - 256*X^3 + 120*X^4 + 120*X^5)*G = -32*X^7 + 128*X^8 - 128*X^9 := by
    linear_combination (-2 + 14*X - 28*X^2 + 42*X^4 - 14*X^5 - 12*X^6)*h2 - (12 - 52*X + 16*X^2 + 128*X^3 - 60*X^4 - 60*X^5)*hG + (1 - 10*X + 39*X^2 - 72*X^3 + 55*X^4 + 6*X^5 - 27*X^6 + 4*X^7 + 4*X^8)*S*h1 - (2 - 20*X + 78*X^2 - 144*X^3 + 110*X^4 + 12*X^5 - 54*X^6 + 8*X^7 + 8*X^8)*derivative ℚ S*hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key : -12*(X^2*derivative ℚ (derivative ℚ G)) - 12*(X*(X^2*derivative ℚ (derivative ℚ G))) + 256*(X^2*(X^2*derivative ℚ (derivative ℚ G))) - 188*(X^3*(X^2*derivative ℚ (derivative ℚ G))) - 444*(X^4*(X^2*derivative ℚ (derivative ℚ G))) + 196*(X*derivative ℚ G) - 288*(X*(X*derivative ℚ G)) - 2088*(X^2*(X*derivative ℚ G)) + 2460*(X^3*(X*derivative ℚ G)) + 3720*(X^4*(X*derivative ℚ G)) + 1176*(X*G) + 1648*(X^2*G) - 8400*(X^3*G) - 9720*(X^4*G) = 896*X^8 := by
    refine mul_left_cancel₀ (a := -1 + 5*X - 7*X^2 + X^3 + 2*X^4) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (49*X + 23*X^2 - 347*X^3)*T + (-3*X^2 - 9*X^3 + 37*X^4)*T1
  have h := congrArg (coeff (m+12)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)

theorem main :
    (∃ S : PS, constantCoeff S = 1 ∧ S^2 = (1+X)*(1-3*X) ∧
      2*X^7*mk a = (2*X-1)*(S*(X-1)*(X^2+2*X-1)+X^4-4*X^3-2*X^2+4*X-1)) ∧
    ∀ n : ℕ, 5 ≤ n →
      -((n:ℚ)+7)*(3*(n:ℚ)-31)*a n + 3*(-(n:ℚ)^2-35*n-76)*a (n-1) +
      2*(32*(n:ℚ)^2+27*n-459)*a (n-2) + (-47*(n:ℚ)^2+286*n-204)*a (n-3)
      -3*(37*(n:ℚ)-51)*((n:ℚ)-2)*a (n-4) = 0 := by
  constructor
  · obtain ⟨S,c,r,g⟩ := formula
    refine ⟨S,c,r.trans (by ring),?_⟩
    unfold G H at g
    linear_combination g
  · intro n h
    linear_combination recurrence n h
#print axioms Rows.main
#print axioms Rows.formula
end
end Rows
