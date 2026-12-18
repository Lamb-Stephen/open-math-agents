import Certificate
namespace Cube
open Finset
noncomputable section

def evalTest (X : Mat ℝ) (t : Test) := ∑ a, ∑ b, (coeff t a b : ℝ)*X a b

theorem recover (X : Mat ℝ) (hs : ∀ a b, M a b = 0 → X a b = 0)
    (i j : I) (nz : M i j ≠ 0) :
    (∑ k, (inv i j k : ℝ)*evalTest X (tests k)) = 24*X i j := by
  unfold evalTest
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ a, ∑ b, if a=i ∧ b=j then 24*X a b else 0 := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      by_cases r : M a b = 0
      · simp [hs a b r]
      have c := certificate i j nz a b r
      rw [← twenty] at c
      have e := congrArg (fun z : ℤ => (z:ℝ)) c
      by_cases h : a=i ∧ b=j
      · simp only [if_pos h, Int.cast_sum,Int.cast_mul,Int.cast_ofNat] at e
        simp only [← mul_assoc,← sum_mul,e,if_pos h]
      · simp only [if_neg h, Int.cast_sum,Int.cast_mul,Int.cast_zero] at e
        simp only [← mul_assoc,← sum_mul,e,if_neg h,zero_mul]
    _ = _ := by simp [ite_and]
end
end Cube
