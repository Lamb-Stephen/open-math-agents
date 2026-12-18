import Rows
namespace Rows
open PowerSeries
noncomputable section

def F : ℕ → PowerSeries ℚ
| 0 => 0
| d+1 => mk (fun n => r n d)
def H : PowerSeries ℚ := mk a

lemma cumulative : (1-X)*H = X + X*(X*F 4) := by
  rw [sub_mul,one_mul]
  ext n
  match n with
  | 0 => simp [H,a]
  | 1 => simp [H,a,F,T]
  | n+2 =>
    simp only [map_sub,map_add,coeff_succ_X_mul,H,coeff_mk,coeff_X,
      show n+2 ≠ 1 by omega,if_false,diff,F]
    ring

lemma row (d : ℕ) : F (d+1) = C (seed d) + X*(F d+F (d+1)+F (d+2)) := by
  ext n
  cases n with
  | zero => simp [F,r]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,coeff_C_of_ne_zero (by omega),zero_add]
    cases d <;> simp [F,r]

def E (q : PowerSeries ℚ) (d : ℕ) := X*F (d+1) - q*X*F d
lemma evolve (q : PowerSeries ℚ) (h : q=X+X*q+X*q^2) (d : ℕ) :
    E q d = q*C (seed d) + q*E q (d+1) := by
  unfold E
  linear_combination q*row d - F (d+1)*h

lemma tailZero (q : PowerSeries ℚ) (h : q=X+X*q+X*q^2) :
    E q 5 = 0 := by
  have f (k i : ℕ) : X^k ∣ E q (i+5) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [evolve q h, show seed (i+5) = 0 by rfl,map_zero,mul_zero,zero_add,pow_succ']
      exact mul_dvd_mul ⟨1+q+q^2,by linear_combination h⟩ (ih (i+1))
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (f (n+1) 0) n (by omega)
end
end Rows
