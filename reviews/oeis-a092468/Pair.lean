import Tilt
import Ties
import Mathlib.Algebra.BigOperators.Intervals

namespace Ratio
open Finset
noncomputable section

def keep (n s j : ℕ) := if n-s ≤ j ∧ j ≤ s-j then weight n s j else 0
def part (n s : ℕ) := ∑ j ∈ range (s+1), keep n s j
def A (n : ℕ) := ∑ s ∈ range (n+1), part n s

lemma symm (n s j : ℕ) (hj : j ≤ s) : weight n s (s-j) = weight n s j := by
  rw [weight,weight,Nat.choose_symm hj]

lemma lower (n s j : ℕ) (hs : s ≤ n) (hj : j ≤ s) :
    weight n s j ≤ keep n s j + keep n s (s-j) + (1/ρ)^n := by
  have hp := rho
  unfold keep
  rw [symm n s j hj]
  by_cases c : j ≤ s-j <;> split_ifs
  all_goals first
    | linarith [show 0 ≤ weight n s j by unfold weight; positivity,show 0 ≤ (1/ρ)^n by positivity]
    | exact (by simpa using tail n s j hs hj (by omega))
    | exact (by simpa [symm n s j hj] using tail n s (s-j) hs (by omega) (by omega))

lemma upper (n s j : ℕ) (hs : s ≤ n) (hj : j ≤ s) :
    keep n s j + keep n s (s-j) ≤ weight n s j +
      (if j=s/2 then δ n*term (3*n) s else 0) := by
  have hp : 0 ≤ δ n*term (3*n) s := by unfold δ term; positivity
  have hw : 0 ≤ weight n s j := by unfold weight; positivity
  unfold keep
  rw [symm n s j hj]
  split_ifs <;> try omega
  all_goals try linarith
  have eq : s = 2*j := by omega
  subst s
  apply add_le_add le_rfl
  rw [weight,term,mul_left_comm (δ n)]
  exact mul_le_mul_of_nonneg_left (smallTie n j (by omega)) (by positivity)

lemma allJ (n s : ℕ) : ∑ j ∈ range (s+1), weight n s j = term (3*n) s := by
  simp only [weight,← mul_sum,← Nat.cast_sum,Nat.sum_range_choose,term,Nat.cast_pow,Nat.cast_ofNat]

lemma reflect (n s : ℕ) : ∑ j ∈ range (s+1), keep n s (s-j) = part n s := by
  simpa [part] using sum_range_reflect (keep n s) (s+1)
end
end Ratio
