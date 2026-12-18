import Law
import Mathlib.RingTheory.PowerSeries.Basic
namespace Cows
noncomputable section
open PowerSeries
def den : PowerSeries ℤ := (1 + X^2 - X^3)*(1-X-X^3)*(1-X-2*X^2-X^3)
def num : PowerSeries ℤ := X*(1-X)*(1+X-5*X^3-5*X^4-3*X^5+X^6+2*X^7+X^8)

theorem gf : mk a * den = num := by
  have l : mk a * den =
      mk a - mk a*X^1*C 2 - mk a*X^3*C 3 + mk a*X^4*C 3 + mk a*X^5*C 3 +
        mk a*X^6*C 3 - mk a*X^8 - mk a*X^9 := by
    unfold den
    rw [map_ofNat,map_ofNat]
    ring
  have r : num = X^1-X^3-X^4*C 5+X^6*C 2+X^7*C 4+X^8-X^9-X^10 := by
    unfold num
    rw [map_ofNat,map_ofNat,map_ofNat]
    ring
  rw [l,r]
  ext n
  simp only [map_add,map_sub,coeff_mul_C,coeff_mul_X_pow',coeff_mk,coeff_X_pow]
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,_⟩ := initial
  rcases n with _|_|_|_|_|_|_|_|_|_|_|n
  all_goals try norm_num [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10]
  simp (disch := omega) only [if_neg]
  change a (n+11) - a (n+10)*2 - a (n+8)*3 + a (n+7)*3 +
    a (n+6)*3 + a (n+5)*3 - a (n+3) - a (n+2) = _
  have h := corrected n
  unfold diff at h
  linarith
end
end Cows
