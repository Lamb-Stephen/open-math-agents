import Chain
import Mathlib.RingTheory.PowerSeries.Basic
namespace Bend
noncomputable section
open PowerSeries

def Formula (x : ℕ → ℝ) : Prop :=
  mk x * ((1 + X) * (1 - 2*X + X^2 - 2*X^3 + X^4)) =
    -(1 - 3*X - 2*X^2 + X^3 + 2*X^4)

theorem gf {x : ℕ → ℝ} (i : Initial x) (h : Law x) : Formula x := by
  obtain ⟨a,b,c,d,e⟩ := i
  unfold Formula
  rw [show mk x * ((1 + X) * (1 - 2*X + X^2 - 2*X^3 + X^4)) =
    mk x - mk x*X^1 - mk x*X^2 - mk x*X^3 - mk x*X^4 + mk x*X^5 by ring,
    show -(1 - 3*X - 2*X^2 + X^3 + 2*X^4 : PowerSeries ℝ) =
     -(X^0 - X^1*C 3 - X^2*C 2 + X^3 + X^4*C 2) by rw [map_ofNat,map_ofNat];ring]
  ext n
  simp only [map_neg,map_add,map_sub,coeff_mul_C,coeff_mul_X_pow',coeff_mk,coeff_X_pow]
  rcases n with _|_|_|_|_|n
  all_goals try norm_num [a,b,c,d,e]
  simp (disch := omega) only [if_neg]
  change x (n+5)-x (n+4)-x (n+3)-x (n+2)-x (n+1)+x n = _
  have r := h n
  linarith
end
end Bend
