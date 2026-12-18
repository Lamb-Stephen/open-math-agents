import Table
import Series
namespace Croft
open PowerSeries
noncomputable section

theorem polynomial (p : ℕ) (hp : p ≤ 32) : numerator term p = numerator block p := by
  unfold numerator
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [first i ((Finset.mem_range.mp hi).trans_le hp)]

def denominator : PowerSeries ℚ :=
  (1-X)*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1-X^2+X^4)*(1+X^4)*(1-X^4+X^8)

theorem printed_formula : series printed * denominator = numerator block 24 := by
  rw [denominator,factor,periodic printed 24 (by
    intro n;unfold printed;rw [show (n+24)%24=n%24 by omega])]
  unfold numerator
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [printed,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

theorem false_formula : series term * denominator ≠ numerator block 24 := by
  intro eq
  rw [denominator,factor,mul_sub,mul_one] at eq
  have e := congrArg (coeff (24+1)) eq
  rw [map_sub,coeff_mul_X_pow',coef] at e
  norm_num [series,divergence.1,divergence.2.2] at e

theorem main :
    (∀ n, term n = digitLucas (Nat.nth good n - 1)) ∧
    (∀ n, term (n+32) = term n) ∧
    (∀ p, 0 < p → (∀ n, term (n+p) = term n) → 32 ≤ p) ∧
    series term * (1-X^32) = numerator block 32 ∧
    series term * denominator ≠ numerator block 24 ∧
    series printed * denominator = numerator block 24 :=
  ⟨fun _ => (same _).symm,period,least,(periodic term 32 period).trans (polynomial 32 le_rfl),
    false_formula,printed_formula⟩
end
end Croft
#print axioms Croft.indexed
#print axioms Croft.same
#print axioms Croft.all_terms
#print axioms Croft.mismatch
#print axioms Croft.main
