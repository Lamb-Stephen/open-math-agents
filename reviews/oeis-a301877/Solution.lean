import Barker
import Failure
namespace Cows
open PowerSeries

theorem fails (k : ℕ) (h : 10 < k) :
    a k ≠ 7*a (k-1) - 18*a (k-2) + 20*a (k-3) - 6*a (k-4) -
      6*a (k-5) + 5*a (k-6) - a (k-7) := by
  have ne : err k ≠ 0 := by
    by_cases l : k < 19
    · exact early k h l
    obtain ⟨n,rfl⟩ : ∃ n, k = n+19 := ⟨k-19,by omega⟩
    exact (late n).ne
  unfold err at ne
  intro e
  apply ne
  linarith

theorem main :
    (mk a * ((1+X^2-X^3)*(1-X-X^3)*(1-X-2*X^2-X^3)) =
      X*(1-X)*(1+X-5*X^3-5*X^4-3*X^5+X^6+2*X^7+X^8)) ∧
    (∀ k : ℕ, 10 < k →
      a k = 2*a (k-1)+3*a (k-3)-3*a (k-4)-3*a (k-5)-3*a (k-6)+a (k-8)+a (k-9)) ∧
    (∀ k : ℕ, 10 < k →
      a k ≠ 7*a (k-1)-18*a (k-2)+20*a (k-3)-6*a (k-4)-6*a (k-5)+5*a (k-6)-a (k-7)) := by
  refine ⟨gf,?_,fails⟩
  intro k h
  obtain ⟨n,rfl⟩ : ∃ n, k = n+11 := ⟨k-11,by omega⟩
  change a (n+11) = 2*a (n+10)+3*a (n+8)-3*a (n+7)-3*a (n+6)-3*a (n+5)+a (n+3)+a (n+2)
  have e := corrected n
  unfold diff at e
  linarith
end Cows
#print axioms Cows.blocks
#print axioms Cows.formula
#print axioms Cows.corrected
#print axioms Cows.gf
#print axioms Cows.certificate
#print axioms Cows.fails
#print axioms Cows.main
