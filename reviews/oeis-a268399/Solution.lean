import Laws
import Initial
namespace Below
open PowerSeries
noncomputable section

def R3 (n : ℕ) : ℚ :=
    (-((n:ℚ)+2)*(641*(n:ℚ)-5292))*a n +
    (-641*(n:ℚ)^2-1681*(n:ℚ)+22692)*a (n-1) +
    (-4067*(n:ℚ)^2+10502*(n:ℚ)+80184)*a (n-2) +
    (6*(5629*(n:ℚ)-11668)*(2*(n:ℚ)-11))*a (n-3)

def R2 (n : ℕ) : ℚ :=
    (((n:ℚ)+2)*(1023*(n:ℚ)^2-11311*(n:ℚ)+23730))*a n +
    (1023*(n:ℚ)^3+15038*(n:ℚ)^2-85751*(n:ℚ)+44490)*a (n-1) +
    (-10*(2*(n:ℚ)-9)*(1023*(n:ℚ)^2-2563*(n:ℚ)+1450))*a (n-2)

theorem main :
    (S^2 = 1-4*X ∧ constantCoeff S = 1) ∧
    8*X^2*mk a = -((-1+S+2*X)^2*(-1+S+X*(2*S+X+5*S*X-10*X^2))) ∧
    (∀ n, 5 ≤ n → (R3 n = 0 ↔ 7 ≤ n)) ∧
    (∀ n, 5 ≤ n → (R2 n = 0 ↔ 6 ≤ n)) := by
  refine ⟨⟨radical,branch⟩,printed,?_,?_⟩
  · intro n h
    refine ⟨?_,order3 n⟩
    intro e
    by_contra! l
    have p : n=5 ∨ n=6 := by omega
    rcases p with rfl|rfl <;>
      norm_num [R3,first.1,first.2,start 2 (by decide),start 3 (by decide),start 4 (by decide)] at e
  · intro n h
    refine ⟨?_,order2 n⟩
    intro e
    by_contra! l
    have p : n=5 := by omega
    subst n
    norm_num [R2,first.1,start 3 (by decide),start 4 (by decide)] at e
end
end Below

#print axioms Below.count
#print axioms Below.descend
#print axioms Below.d4
#print axioms Below.printed
#print axioms Below.order3
#print axioms Below.order2
#print axioms Below.main
