import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace Plane
open Finset

def conv (f g : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range (n+1), n.choose i * (f i * g (n-i))

def w : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,r => 2*n*w n r + r*w n (r+1)

theorem split_conv (f g : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = ∑ i ∈ range (n+1),
      n.choose i * (f (i+1) * g (n-i) + f i * g (n-i+1)) := by
  unfold conv
  rw [sum_range_succ']
  have h : ∀ i ∈ range (n+1), (n+1).choose (i+1) * (f (i+1) * g (n+1-(i+1))) =
      n.choose i * (f (i+1)*g (n-i)) +
      n.choose (i+1) * (f (i+1) * g (n+1-(i+1))) := by
    intro i _
    rw [Nat.choose_succ_succ,add_mul,Nat.add_sub_add_right]
  rw [sum_congr rfl h,sum_add_distrib,add_assoc]
  let H := fun i => n.choose i * (f i * g (n+1-i))
  have t : (∑ i ∈ range (n+1), H (i+1)) + H 0 = ∑ i ∈ range (n+1), H i := by
    rw [← sum_range_succ',sum_range_succ]
    simp [H]
  have e : (n+1).choose 0 * (f 0 * g (n+1-0)) = H 0 := by simp [H]
  rw [e,t,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold H
  rw [show n+1-i=n-i+1 by omega,mul_add]

theorem convolution (n r s : ℕ) :
    conv (fun i => w i r) (fun i => w i s) n = w n (r+s) := by
  induction n generalizing r s with
  | zero => simp [conv,w]
  | succ n ih =>
    rw [split_conv,w]
    have e : (r+s)*w n (r+s+1) = r*w n (r+1+s) + s*w n (r+(s+1)) := by
      rw [show r+1+s=r+s+1 by omega,← add_assoc,add_mul]
    rw [e,← ih r s,← ih (r+1) s,← ih r (s+1)]
    unfold conv
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp only [w]
    have u : 2*n=2*i+2*(n-i) := by omega
    rw [u]
    ring

def count (n : ℕ) := w n 1

theorem zero : count 0 = 1 := rfl

theorem recursion (n : ℕ) :
    count (n+1) = 2*n*count n + conv count count n := by
  unfold count
  rw [w,one_mul,convolution]

end Plane
