import High
namespace Simsun
open Real Finset

lemma pick (p : ℕ) (hp : 1 < (p:ℝ)) (hl : 4 ≤ log p) :
    ∃ k : ℕ, u p ≤ k ∧ 2*k ≤ p ∧ (p:ℝ)^(3*k) ≤ exp 6 ^ p := by
  have h0 : 0 < log p := by linarith
  have pp : (0:ℝ)<p := by linarith
  have h : 1 ≤ u p := by
    rw [u,le_div_iff₀ h0]
    linarith [log_le_sub_one_of_pos pp]
  let k := ⌊2*u p⌋₊
  have lo : 2*u p < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : (k:ℝ) ≤ 2*u p := Nat.floor_le (by linarith)
  have t : (k:ℝ)*log p ≤ 2*p := by
    unfold u at hi
    rw [← mul_div_assoc] at hi
    exact (le_div_iff₀ h0).mp hi
  refine ⟨k,by linarith,?_,?_⟩
  · have v : 2*(k:ℝ) ≤ p := by nlinarith
    exact_mod_cast v
  · conv_lhs => lhs;rw [← exp_log pp]
    rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    push_cast
    linarith

lemma compare (p k : ℕ) (hk : 2*k ≤ p) :
    (k:ℝ)^(2*p)*(p:ℝ)^p ≤ (p:ℝ)^(3*k) * (2*exp 1)^p * A p := by
  have z : 2*k ≤ 2*p := by omega
  have g : k ≤ p := by omega
  have h1 : (k:ℝ)^(2*p-2*k)*(w (p-k):ℝ) ≤ A p := by
    rw [rewriteA]
    have b := Nat.mul_le_mul_right (w (p-k)) (bottom p k (by omega))
    have t := b.trans (single_le_sum (f:=fun i => c (2*p) i * w (p-i))
      (fun i _ => Nat.zero_le _) (show k ∈ range (p+1) from mem_range.mpr (by omega)))
    exact_mod_cast t
  have h2 : (p:ℝ)^(p-k) ≤ (2*exp 1)^p * w (p-k) := by
    have x : (p:ℝ) ≤ 2*((p-k:ℕ):ℝ) := by exact_mod_cast (show p≤2*(p-k) by omega)
    apply (pow_le_pow_left₀ (by positivity) x (p-k)).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (wlo (p-k)) (by positivity : (0:ℝ)≤2^(p-k))).trans
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith [add_one_le_exp 1]) (by omega)) (by positivity)
  have h3 : (k:ℝ)^(2*k) ≤ (p:ℝ)^(2*k) := by gcongr
  calc
    _ = (k:ℝ)^(2*p-2*k) * k^(2*k) * (p^(p-k)*(p:ℝ)^k) := by
      rw [← pow_add,← pow_add,Nat.sub_add_cancel z,Nat.sub_add_cancel g]
    _ ≤ (k:ℝ)^(2*p-2*k) * p^(2*k) * (((2*exp 1)^p * w (p-k))*(p:ℝ)^k) := by gcongr
    _ = (p:ℝ)^(3*k) * (2*exp 1)^p * ((k:ℝ)^(2*p-2*k)*w (p-k)) := by
      rw [show 3*k=2*k+k by omega,pow_add];ring
    _ ≤ _ := by gcongr
end Simsun
