import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
namespace Below
noncomputable section
open PowerSeries
abbrev PS := PowerSeries ℚ

theorem unique (f : ℕ → PS) (y : PS)
    (e : ∀ i, f i = X * (y * f (i+1))) (i : ℕ) : f i = 0 := by
  have d (k j : ℕ) : X^k ∣ f j := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      obtain ⟨z,h⟩ := ih (j+1)
      rw [e j,h]
      exact ⟨y*z,by ring⟩
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (d (n+1) i) n (by omega)

theorem descend (f : ℕ → PS) (y : PS) (c : y = 1+X*y^2)
    (e : ∀ i, f (i+1) = f i + X*f (i+2)) (i : ℕ) :
    f (i+1) = y * f i := by
  apply sub_eq_zero.mp
  apply unique (fun j => f (j+1) - y*f j) y _ i
  intro j
  linear_combination y * (e j) - f (j+1) * c
end
end Below
