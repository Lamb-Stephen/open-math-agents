import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/- Adapted from ivillar, rexmhall09, OMA #32005, Apache-2.0. Removed OMA wrappers and narrowed imports. -/
namespace Cycle.Third

open PowerSeries

/-- A007387 (offset 1): e(1..8) = 0, 2, 3, 2, 5, 2, 7, 2 and e(n) = e(n-2) + e(n-5) for n ≥ 9;
e(0) = 0 is a convention. -/
def e : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 5
  | 6 => 2
  | 7 => 7
  | 8 => 2
  | (n + 9) => e (n + 7) + e (n + 4)

/-- The correction term of the entry: b(1) = 0, b(2n+1) = 2n+1 and b(2n) = 2; b(0) = 0 is a convention. -/
def b (n : ℕ) : ℤ := if n ≤ 1 then 0 else if n % 2 = 1 then (n : ℤ) else 2

/-- A007392 through the formula of the entry: a(n) = A007387(n) - b(n). -/
def a (n : ℕ) : ℤ := e n - b n

/- The corrected recurrence (n ≥ 13): Mathar's recurrence, which fails at n = 10 and n = 12; and
Mathar's conjectured generating function for A007392. -/

end Cycle.Third

open PowerSeries Cycle.Third

namespace Cycle.Third
open PowerSeries
theorem algebra :
    (∀ n : ℕ, 13 ≤ n →
      a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6) - 2 * a (n - 7) + a (n - 9)) ∧
    (PowerSeries.mk (fun n => a n) * ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2) =
      (X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧)) := by
  have he k : e (k + 9) = e (k + 7) + e (k + 4) := by rw [e]
  have hb k (hk : 2 ≤ k) : b (k + 4) = 2 * b (k + 2) - b k := by
    unfold b
    split_ifs <;> omega
  have hr m : a (m + 13) = 3 * a (m + 11) - 3 * a (m + 9) + a (m + 8) + a (m + 7) - 2 * a (m + 6) + a (m + 4) := by
    have h1 : e (m + 13) = e (m + 11) + e (m + 8) := he _
    have h2 : e (m + 11) = e (m + 9) + e (m + 6) := he _
    have h3 : e (m + 9) = e (m + 7) + e (m + 4) := he _
    have g1 : b (m + 13) = 2 * b (m + 11) - b (m + 9) := hb _ (by omega)
    have g2 : b (m + 11) = 2 * b (m + 9) - b (m + 7) := hb _ (by omega)
    have g3 : b (m + 8) = 2 * b (m + 6) - b (m + 4) := hb _ (by omega)
    unfold a
    linear_combination h1 - 2 * h2 + h3 - g1 + g2 + g3
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    exact hr m
  · ext n
    rw [show ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2 : PowerSeries ℤ) =
      X ^ 9 - X ^ 7 - X ^ 7 + X ^ 6 + X ^ 5 - X ^ 4 - X ^ 4 - X ^ 4 + X ^ 2 + X ^ 2 + X ^ 2 - 1 by ring,
      show (X ^ 10 * (-5 + 3 * X ^ 2) : PowerSeries ℤ) =
      X ^ 12 + X ^ 12 + X ^ 12 - X ^ 10 - X ^ 10 - X ^ 10 - X ^ 10 - X ^ 10 by ring]
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases h : n < 13
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      have := hr m
      simp
      linarith

end Cycle.Third

