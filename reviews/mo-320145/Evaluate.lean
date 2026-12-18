import Build
namespace Narrow
open Finset Polynomial

lemma alternating (n m : ℕ) (h : m ≤ n) :
    (∑ k ∈ range (n+1), (-2:ℤ)^k * m.choose k) = (-1:ℤ)^m := by
  have u := add_pow (-2:ℤ) 1 m
  simp only [one_pow,mul_one,show (-2:ℤ)+1 = -1 by norm_num] at u
  rw [u]
  symm
  apply sum_subset (range_mono (show m+1 ≤ n+1 by omega))
  intro x _ hx
  rw [Nat.choose_eq_zero_of_lt (by simp at hx;omega : m < x),Nat.cast_zero,mul_zero]

lemma formula (e m : ℕ) (h : m ≤ 2^e) :
    2 * (P (2^e)).eval (m:ℤ) = (width (2^e):ℤ) * (1 - (-1:ℤ)^m) := by
  rw [P,eval_finsetSum,Finset.mul_sum,← alternating (2^e) m h,sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [show ∀ t : ℤ, 1-(t+1) = -t by intro t;ring,← neg_mul_eq_mul_neg,Finset.mul_sum]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  simpa only [neg_mul] using partEval e m i (mem_range.mp hi)

theorem values (e m : ℕ) (h : m ≤ 2^e) :
    (P (2^e)).eval (m:ℤ) = 0 ∨ (P (2^e)).eval (m:ℤ) = width (2^e) := by
  have a := formula e m h
  have u : (-1:ℤ)^m = 1 ∨ (-1:ℤ)^m = -1 := by
    clear a h
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ];rcases ih with b|b <;> rw [b] <;> norm_num
  rcases u with b|b
  · left;rw [b] at a;linarith
  · right;rw [b] at a;linarith
end Narrow
