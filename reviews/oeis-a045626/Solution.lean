import Realize
import Packing
import Series
namespace Bend
noncomputable section
open PowerSeries

/-- Integer sequence used in the programs in the entry. -/
def a : ℕ → ℤ
  | 0 => -1
  | 1 => 2
  | 2 => 3
  | 3 => 3
  | 4 => 5
  | n+5 => a (n+4) + a (n+3) + a (n+2) + a (n+1) - a n

theorem integral {s} (h : Chain s) (n : ℕ) : bend s n = (a n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨i,j,k,l,m⟩ := h.initial
    rcases n with _|_|_|_|_|n
    · norm_num [a,i]
    · norm_num [a,j]
    · norm_num [a,k]
    · norm_num [a,l]
    · norm_num [a,m]
    · rw [recurrence h n, a.eq_6,ih n (by omega),ih (n+1) (by omega),
        ih (n+2) (by omega),ih (n+3) (by omega),ih (n+4) (by omega)]
      push_cast
      ring

/-- The rational form of the identity, following the coefficient calculation
in lefttosolve2/open-math-agents, oeis-a045626, PRs 19327 and 39019. -/
theorem rational : mk (fun n => (a n : ℚ)) *
    ((1 + X) * (1 - 2*X + X^2 - 2*X^3 + X^4)) =
      -(1 - 3*X - 2*X^2 + X^3 + 2*X^4) := by
  ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, add_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, a,
      ← map_ofNat (C : ℚ →+* _)] <;> ring

theorem main : (∃ s, Chain s) ∧
    ∀ s, Chain s → Packing s ∧ Law (bend s) ∧ (∀ n, bend s n = (a n : ℝ)) ∧
      Formula (bend s) :=
  ⟨⟨model,exists_chain⟩,fun _ h =>
    ⟨packing h,recurrence h,integral h,gf h.initial (recurrence h)⟩⟩
end
end Bend

#print axioms Bend.other
#print axioms Bend.recurrence
#print axioms Bend.exists_chain
#print axioms Bend.packing
#print axioms Bend.integral
#print axioms Bend.rational
#print axioms Bend.main

