import Four
import Mathlib.Data.Nat.Choose.Central
namespace Below
open PowerSeries
noncomputable section

def s (n : ℕ) := coeff n S
def a (n : ℕ) := (A n n 4 : ℚ)

theorem s_succ (n : ℕ) : s (n+1) = -2*(catalan n : ℚ) := by
  rw [s,S,mul_assoc,← map_ofNat (C : ℚ →+* PS) 2]
  simp only [map_sub,coeff_C_mul,coeff_succ_X_mul,Y,coeff_mk]
  simp

theorem relation (j : ℕ) : ((j:ℚ)+1)*s (j+1) = (4*j-2)*s j := by
  cases j with
  | zero => rw [s_succ];norm_num [s,S]
  | succ n =>
    rw [s_succ,s_succ]
    have p := Nat.succ_mul_centralBinom_succ n
    rw [← succ_mul_catalan_eq_centralBinom,← succ_mul_catalan_eq_centralBinom] at p
    have q := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      (show (n+1)*((n+1+1)*catalan (n+1)) = (n+1)*(2*(2*n+1)*catalan n) by
        rw [p];ring)
    have r := congrArg (fun z : ℕ => (z:ℚ)) q
    push_cast at r ⊢
    linarith

theorem expansion (k : ℕ) :
    2*a (k+4) = -s (k+6) + 2*s (k+5) + s (k+4) + 2*s (k+3) + 5*s (k+2) := by
  have h := congrArg (coeff (k+6)) gf
  simp only [← map_ofNat (C : ℚ →+* PS) 2,← map_ofNat (C : ℚ →+* PS) 4,
    ← map_ofNat (C : ℚ →+* PS) 5,← map_ofNat (C : ℚ →+* PS) 10,
    add_mul,neg_mul,one_mul,pow_succ,pow_zero,mul_assoc,
    map_add,map_sub,map_neg,coeff_C_mul,coeff_succ_X_mul] at h
  simp [coeff_X] at h
  unfold a s
  simp only [diag,up,Nat.add_zero,coeff_mk] at h
  linarith
end
end Below
