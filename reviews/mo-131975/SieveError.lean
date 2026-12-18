import Sieve
namespace Smooth
open Finset
noncomputable section

theorem sieve_err {S : Finset ℕ} (hs : primes S) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 1 ≤ 2^S.card*r ∧
    ∀ x : ℕ, |((clean S x).card:ℝ)-x*r| ≤ 3^S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp,by simp,by intro x; simp [clean]⟩
  | @insert p S out ih =>
    have h : primes S := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨r,hr,u,l,e⟩ := ih h
    have hp := hs p (mem_insert_self _ _)
    have pp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have pos : (0:ℝ)<p := by linarith
    have a : 1/2 ≤ 1-1/(p:ℝ) := by field_simp;linarith
    have b : 1-1/(p:ℝ) ≤ 1 := by simp
    rw [card_insert_of_notMem out,pow_succ,pow_succ]
    refine ⟨r*(1-1/p),mul_nonneg hr (by linarith), (mul_le_of_le_one_right hr b).trans u,?_,?_⟩
    · nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^S.card*r by positivity)
        (show 0 ≤ 1-1/(p:ℝ)-1/2 by linarith)]
    intro x
    have m : ((x/p:ℕ):ℝ) ≤ x/(p:ℝ) := by
      rw [le_div_iff₀ pos];exact_mod_cast Nat.div_mul_le_self x p
    have v : (x:ℝ)/p < (x/p:ℕ)+1 := by
      rw [div_lt_iff₀ pos]
      exact_mod_cast (show x < (x/p+1)*p by
        rw [Nat.add_mul,one_mul,Nat.mul_comm]
        have := Nat.mod_add_div x p
        have := Nat.mod_lt x hp.pos
        omega)
    have z : ((clean (insert p S) x).card:ℝ) + (clean S (x/p)).card = (clean S x).card :=
      by exact_mod_cast sieve_step h hp out x
    have one : (1:ℝ) ≤ 3^S.card := one_le_pow₀ (by norm_num)
    have id : (x:ℝ)*(r*(1-1/p)) = x*r-x/p*r := by ring
    rw [id]
    obtain ⟨w,y⟩ := abs_le.mp (e x)
    obtain ⟨q,t⟩ := abs_le.mp (e (x/p))
    have f := mul_le_mul_of_nonneg_right m hr
    have g := mul_le_mul_of_nonneg_right v.le hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
end
end Smooth
