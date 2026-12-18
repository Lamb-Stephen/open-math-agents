import Convolution
import Mathlib.Combinatorics.Enumerative.Stirling

namespace Plane
open Finset

def term (n r k : ℕ) := Nat.stirlingFirst n k * r.ascFactorial k * 2^(n-k)

theorem term_step (n r k : ℕ) :
    term (n+1) r (k+1) = 2*n*term n r (k+1) + r*term n (r+1) k := by
  have u : r.ascFactorial (k+1) = r * (r+1).ascFactorial k := by
    rw [Nat.ascFactorial_succ,Nat.succ_ascFactorial]
  unfold term
  rw [Nat.stirlingFirst_succ_succ,u,Nat.add_sub_add_right]
  by_cases e : k < n
  · rw [show n-k=n-(k+1)+1 by omega,pow_succ]
    ring
  · rw [Nat.stirlingFirst_eq_zero_of_lt (show n < k+1 by omega)]
    ring

theorem stirling (n r : ℕ) : w n r = ∑ k ∈ range (n+1), term n r k := by
  induction n generalizing r with
  | zero => simp [w,term]
  | succ n ih =>
    have h : (∑ k ∈ range (n+1), 2*n*term n r (k+1)) =
        ∑ k ∈ range (n+1), 2*n*term n r k := by
      let f := fun k => 2*n*term n r k
      have eq := sum_range_succ' f (n+1)
      rw [sum_range_succ f (n+1)] at eq
      have a : f 0 = 0 := by cases n <;> simp [f,term]
      have b : f (n+1) = 0 := by simp [f,term,Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
      rw [a,b,add_zero,add_zero] at eq
      exact eq.symm
    rw [w,ih r,ih (r+1),mul_sum,mul_sum]
    conv => rhs; rw [sum_range_succ']
    simp_rw [term_step]
    rw [sum_add_distrib,h,show term (n+1) r 0 = 0 by simp [term],add_zero]

end Plane
