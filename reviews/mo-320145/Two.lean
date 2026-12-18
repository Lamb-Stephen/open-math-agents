import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Narrow
open Nat

lemma exactTwo (e : ℕ) : ((2^e).factorial).factorization 2 + 1 = 2^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',factorization_factorial_mul prime_two]
    omega

lemma valBound (k : ℕ) (hk : 0 < k) : k.factorial.factorization 2 < k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · rw [show k=2*j by omega,factorization_factorial_mul prime_two]
      have := ih j (by omega) (by omega)
      omega
    · rw [hj,factorial_succ,factorization_mul (by omega) (factorial_ne_zero _),
        Finsupp.add_apply,factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*j+1),
        factorization_factorial_mul prime_two]
      have := factorization_factorial_le_div_pred prime_two j
      omega

lemma quot (e k : ℕ) (hk : 0 < k) (h : k ≤ 2^e) :
    2^(2^e-k) * k.factorial ∣ (2^e).factorial := by
  have a := factorial_dvd_factorial h
  have b : (2^e).factorial / k.factorial ≠ 0 :=
    (Nat.div_pos (le_of_dvd (factorial_pos _) a) (factorial_pos _)).ne'
  have d : 2^(2^e-k) ∣ (2^e).factorial / k.factorial := by
    rw [prime_two.pow_dvd_iff_le_factorization b,factorization_div a,Finsupp.tsub_apply]
    have := exactTwo e
    have := valBound k hk
    omega
  simpa only [Nat.div_mul_cancel a] using Nat.mul_dvd_mul_right d k.factorial

def width (n : ℕ) := n.factorial / 2^(n-1)
lemma width_eq (e : ℕ) : width (2^e) * 2^(2^e-1) = (2^e).factorial := by
  have t := quot e 1 (by decide) (show 0 < (2:ℕ)^e by positivity)
  simp only [factorial_one,mul_one] at t
  exact Nat.div_mul_cancel t

lemma multiple (e k : ℕ) (h : k+1 ≤ 2^e) :
    (k+1).factorial ∣ width (2^e) * 2^k := by
  obtain ⟨l,hl⟩ := quot e (k+1) (by omega) h
  refine ⟨l,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(2^e-(k+1)))
  rw [← Nat.mul_assoc _ (k+1).factorial,← hl,← width_eq, mul_left_comm,← pow_add]
  rw [show 2^e-(k+1)+k=2^e-1 by omega]
end Narrow
