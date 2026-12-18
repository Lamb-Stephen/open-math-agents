import Gap
namespace Anti
open PowerSeries Finset
noncomputable section

def a (n : ℕ) : ℚ := ∑ k ∈ range (n/2+1), T (n-k) k
def H : PS := mk a
def G (m : ℕ) : PS := ∑ d ∈ range (m+1), F d

lemma agree {n m : ℕ} (h : n ≤ m) : coeff n H = coeff n (G m) := by
  rw [G,map_sum,H,coeff_mk,a]
  simp only [cf,t,← sum_filter]
  apply sum_bij' (fun k _ => n-2*k) (fun d _ => (n-d)/2)
  · intro k hk
    simp only [mem_range] at hk
    simp only [mem_filter,mem_range]
    omega
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    simp only [mem_range]
    omega
  · intro k hk
    simp only [mem_range] at hk
    omega
  · intro d hd
    simp only [mem_filter,mem_range] at hd
    omega
  · intro k hk
    simp only [mem_range] at hk
    congr 1 <;> omega

lemma telescope (m : ℕ) :
    (1-4*X+3*X^2)*G (m+1) =
    (1-X)*(1-2*X*F 0) + 2*X*(F (m+2)-F (m+1)) := by
  induction m with
  | zero =>
    have e := side 0
    rw [if_pos rfl] at e
    rw [G,sum_range_succ,sum_range_one]
    linear_combination base + e
  | succ m ih =>
    have e := side (m+1)
    rw [if_neg (by omega)] at e
    rw [show G (m+1+1) = G (m+1)+F (m+1+1) by rw [G,G,sum_range_succ _ (m+1+1)]]
    linear_combination ih + e

lemma total : (1-3*X)*H = 1-2*X*F 0 := by
  apply mul_left_cancel₀ (show (1-X : PS) ≠ 0 by
    intro e; have := congrArg constantCoeff e; simp at this)
  rw [← mul_assoc,show (1-X)*(1-3*X : PS) = 1-4*X+3*X^2 by ring]
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  apply X_pow_dvd_iff.mp _ n (Nat.lt_succ_self n)
  have d : X^(n+1) ∣ H - G (n+1) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,agree (m:=n+1) (by omega),sub_self]
  have f (i : ℕ) (h : n < i) : X^(n+1) ∣ F i := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [cf, small (by omega)]
  rw [show (1-4*X+3*X^2)*H-(1-X)*(1-2*X*F 0) =
    (1-4*X+3*X^2)*(H-G (n+1)) + 2*X*(F (n+2)-F (n+1)) by
      linear_combination telescope n]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right
    (dvd_sub (f _ (by omega)) (f _ (by omega))) _)
end
end Anti
