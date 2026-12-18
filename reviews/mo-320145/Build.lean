import Two
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.Pochhammer
namespace Narrow
open Polynomial Finset
noncomputable section
def c (n k : ℕ) : ℤ :=
  (-1:ℤ)^k * ((width n * 2^k / (k+1).factorial : ℕ):ℤ)

def part (n k : ℕ) : ℤ[X] := C (c n k) * descPochhammer ℤ (k+1)
def P (n : ℕ) := ∑ k ∈ range n, part n k

lemma top (e k : ℕ) (h : k+1 = 2^e) : c (2^e) k ≠ 0 := by
  have u := width_eq e
  rw [← h] at u
  simp only [Nat.add_sub_cancel] at u
  rw [← h,c,u,Nat.div_self (Nat.factorial_pos _)]
  simp

lemma degP (e : ℕ) : (P (2^e)).natDegree = 2^e := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^e ≠ 0 by positivity)
  have l : (part (2^e) k).natDegree = k+1 := by
    rw [part,natDegree_C_mul (top e k h.symm),descPochhammer_natDegree]
  have a (s : Finset ℕ) (hs : ∀ i ∈ s, i < k) : (∑ i ∈ s, part (2^e) i).natDegree ≤ k := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi]
      apply natDegree_add_le_of_degree_le
      · unfold part
        exact (natDegree_mul_le.trans (by rw [natDegree_C,zero_add,descPochhammer_natDegree]
                                          exact hs i (mem_insert_self _ _)))
      · exact ih (fun j hj => hs j (mem_insert_of_mem hj))
  unfold P
  rw [show range (2^e) = range (k+1) by rw [h],sum_range_succ]
  rw [natDegree_add_eq_right_of_natDegree_lt,l,h]
  rw [l]
  exact Nat.lt_succ_of_le (a _ (fun _ h => mem_range.mp h))

lemma partEval (e m k : ℕ) (hk : k < 2^e) :
    2 * (part (2^e) k).eval (m:ℤ) =
      -(width (2^e):ℤ) * ((-2:ℤ)^(k+1) * m.choose (k+1)) := by
  rw [part,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,c,Nat.cast_mul]
  have h : (((width (2^e)*2^k / (k+1).factorial:ℕ):ℤ) * (k+1).factorial) =
      (width (2^e):ℤ)*2^k := by exact_mod_cast Nat.div_mul_cancel (multiple e k hk)
  rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow,pow_succ,pow_succ]
  linear_combination 2*(-1:ℤ)^k * (m.choose (k+1):ℤ) * h
end
end Narrow
