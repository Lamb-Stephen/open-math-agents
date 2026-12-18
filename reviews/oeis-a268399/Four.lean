import Upper
namespace Below
open PowerSeries
noncomputable section

theorem d0 : diag 0 = Y^2 := by rw [eqn 0,u0];simp
theorem d1 : diag 1 = X^2*Y^4 := by rw [eqn 1,u1,d0];norm_num;ring
theorem d2 : diag 2 = X^3*Y^4*(1+Y) := by
  rw [eqn 2,u2,d1,d0,if_neg (by decide)]
  linear_combination (-X^3*Y^4)*cat
theorem d3 : diag 3 = X^4*Y^4*(2+2*Y+Y^2) := by
  rw [eqn 3,u3,d2,d1,d0,if_neg (by decide)]
  linear_combination (-X^4*Y^4*(3+Y))*cat
theorem d4 : diag 4 = X^5*Y^4*(5+5*Y+3*Y^2+Y^3) := by
  rw [eqn 4,u4,d3,d2,d1,d0,if_neg (by decide)]
  linear_combination (-X^5*Y^4*(9+4*Y+Y^2))*cat

set_option maxHeartbeats 800000 in
theorem gf : (2:PS)*X^2*diag 4 =
    1-4*X+X^2-X^4+10*X^5+(-1+2*X+X^2+2*X^3+5*X^4)*S := by
  rw [d4,S]
  linear_combination (-2*X^6*Y^5 - 6*X^6*Y^4 - 10*X^6*Y^3 - 10*X^6*Y^2 -
    2*X^5*Y^4 - 4*X^5*Y^3 - 4*X^5*Y^2 + 10*X^5 - 2*X^4*Y^3 -
    2*X^4*Y^2 + 4*X^4 - 2*X^3*Y^2 + 2*X^3 - 2*X^2*Y + 2*X^2 - 2*X)*cat
end
end Below
