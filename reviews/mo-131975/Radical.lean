import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Smooth
open Finset
noncomputable section

def A : ℝ := 6^36
lemma A1 : 1 ≤ A := one_le_pow₀ (by norm_num)
lemma radical (n : ℕ) (hn : 0<n) :
    (6:ℝ)^n.primeFactors.card ≤ A*Real.sqrt n := by
  let S := n.primeFactors
  have e : (36:ℕ)^S.card ≤ n*36^36 := by
    calc
      _ = ∏ _i ∈ S, (36:ℕ) := by simp
      _ ≤ ∏ i ∈ S, i*(if i<36 then 36 else 1) := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro i hi
        have := (Nat.prime_of_mem_primeFactors hi).pos
        split <;> omega
      _ ≤ _ := by
        rw [prod_mul_distrib,← prod_filter,prod_const]
        have r : (S.filter (fun i => i<36)).card ≤ 36 := by
          simpa using (card_le_card (t := range 36) (s := S.filter (fun i => i<36))
            (fun i hi => mem_range.mpr (mem_filter.mp hi).2))
        exact Nat.mul_le_mul (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
          (Nat.pow_le_pow_right (by decide) r)
  have c : (36:ℝ)^S.card ≤ n*36^36 := by exact_mod_cast e
  have u : ((6:ℝ)^S.card)^2 ≤ (A*Real.sqrt n)^2 := by
    unfold A
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,← pow_mul,Nat.mul_comm _ 2,
      Nat.mul_comm 36 2,pow_mul,pow_mul,show (6:ℝ)^2=36 by norm_num,mul_comm _ (n:ℝ)]
    exact c
  exact le_of_sq_le_sq u (by have := A1; positivity)
end
end Smooth
