import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Wave
open PowerSeries Complex
noncomputable section

def gap (w : ℕ → ℤ) (n : ℕ) := w (n+1) - w n

structure Fits (w : ℕ → ℤ) (c : ℝ) : Prop where
  rounded : ∀ n : ℕ, 1 ≤ n → (w n : ℝ) - 1/2 ≤ c*n^2 ∧ c*n^2 ≤ (w n : ℝ) + 1/2
  nine : w 9 = 73813
  thirteen : w 13 = 154004
  g10 : gap w 10 = 19136
  g11 : gap w 11 = 20959
  g12 : gap w 12 = 22782
  g13 : gap w 13 = 24604

variable {w : ℕ → ℤ} {c : ℝ}

theorem bound (h : Fits w c) : 26427 ≤ gap w 14 := by
  have l := (h.rounded 9 (by decide)).1
  have u := (h.rounded 15 (by decide)).2
  rw [h.nine] at l
  norm_num at l u
  have a : (205034 : ℝ) < (w 15 : ℝ) := by linarith
  have b : (205034 : ℤ) < w 15 := by exact_mod_cast a
  have r := h.g13
  unfold gap at *
  change w 14 - w 13 = 24604 at r
  change 26427 ≤ w 15 - w 14
  have := h.thirteen
  omega

def F (w : ℕ → ℤ) : PowerSeries ℤ :=
  mk fun k => if k = 0 then 0 else gap w k

theorem main (h : Fits w c) :
    F w * ((1-X)^2*(1+X^2)) ≠ X*(2734-912*X+2735*X^2-912*X^3) ∧
    (gap w 14 : ℂ) ≠ (3646 + (-I)^14 + I^14 + 7290*14)/4 ∧
    gap w 14 ≠ 2*gap w 13 - 2*gap w 12 + 2*gap w 11 - gap w 10 := by
  have b := bound h
  refine ⟨?_,?_,?_⟩
  · intro eq
    rw [show F w * ((1-X)^2*(1+X^2)) =
        F w - F w*X^1*2 + F w*X^2*2 - F w*X^3*2 + F w*X^4 by ring,
      show (X*(2734-912*X+2735*X^2-912*X^3) : PowerSeries ℤ) =
        X^1*C 2734 - X^2*C 912 + X^3*C 2735 - X^4*C 912 by
          simp only [map_ofNat];ring] at eq
    have e := congrArg (coeff 14) eq
    simp only [← map_ofNat (C : ℤ →+* PowerSeries ℤ) 2, F, map_add,map_sub,
      coeff_mul_C,coeff_mul_X_pow',coeff_mk,coeff_X_pow] at e
    norm_num [h.g10,h.g11,h.g12,h.g13] at e
    omega
  · have v : (3646 + (-I)^14 + I^14 + 7290*14)/4 = (26426 : ℂ) := by
      rw [show 14 = 2*7 by decide,pow_mul,pow_mul,neg_sq,I_sq]
      norm_num
    rw [v]
    exact_mod_cast (show gap w 14 ≠ 26426 by omega)
  · rw [h.g10,h.g11,h.g12,h.g13]
    omega
end
end Wave
#print axioms Wave.bound
#print axioms Wave.main
