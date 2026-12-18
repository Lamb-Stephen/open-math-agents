import Link
namespace Cycle
open PowerSeries

theorem a007390 :
    ((1-X)^2*(1+X)^2*(1-X-X^2) * mk a =
      (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 7 < n → a n = a (n-1)+3*a (n-2)-2*a (n-3)-3*a (n-4)
      +a (n-5)+a (n-6)) := by
  rw [first]
  exact Lucas.algebra

def mathar (n : ℕ) : Prop :=
  b n = 3 * b (n - 2) - 3 * b (n - 4) + b (n - 5) + b (n - 6) - 2 * b (n - 7) + b (n - 9)

theorem a007392 :
    (∀ n : ℕ, 13 ≤ n → mathar n) ∧
    (mk b * ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2) =
      (X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧)) ∧
    ¬mathar 10 ∧ ¬mathar 12 := by
  unfold mathar
  rw [second]
  exact ⟨Third.algebra.1,Third.algebra.2,by decide,by decide⟩
end Cycle

#print axioms Cycle.stable_of_local
#print axioms Cycle.thirdOK
#print axioms Cycle.enumerated
#print axioms Cycle.first
#print axioms Cycle.second
#print axioms Cycle.a007390
#print axioms Cycle.a007392
