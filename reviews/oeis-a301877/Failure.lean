import Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
namespace Cows

theorem posN (n : ℕ) : 1 ≤ N n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|_|n
    · decide
    · decide
    · decide
    · rw [N.eq_4]
      have := ih n (by omega)
      omega

theorem late (n : ℕ) : err (n+19) < 0 := by
  have p (k : ℕ) : 0 ≤ (N k : ℤ)-1 := by have := posN k;omega
  have x := p n
  have y := p (n+1)
  have z := p (n+2)
  have h : 0 < residual (N n-1) (N (n+1)-1) (N (n+2)-1) := by
    unfold residual
    positivity
  linarith [certificate n]

theorem early (n : ℕ) (l : 11 ≤ n) (r : n < 19) : err n ≠ 0 := by
  obtain ⟨_,_,_,_,h4,h5,h6,h7,h8,h9,h10,h11⟩ := initial
  have h12 : a 12 = 2086 := by
    have t := corrected 1
    unfold diff at t
    norm_num at t
    linarith
  have h13 : a 13 = 4469 := by
    have t := corrected 2
    unfold diff at t
    norm_num at t
    linarith
  have h14 : a 14 = 9570 := by
    have t := corrected 3
    unfold diff at t
    norm_num at t
    linarith
  have h15 : a 15 = 20548 := by
    have t := corrected 4
    unfold diff at t
    norm_num at t
    linarith
  have h16 : a 16 = 44118 := by
    have t := corrected 5
    unfold diff at t
    norm_num at t
    linarith
  have h17 : a 17 = 94689 := by
    have t := corrected 6
    unfold diff at t
    norm_num at t
    linarith
  have h18 : a 18 = 203318 := by
    have t := corrected 7
    unfold diff at t
    norm_num at t
    linarith
  interval_cases n <;> norm_num [err,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
end Cows
