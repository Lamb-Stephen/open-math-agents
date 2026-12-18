import Weight
namespace Simsun
noncomputable section
open Real Finset

def u (p : ℕ) : ℝ := p / log p
def scale (p : ℕ) := u p ^ 2 * (p:ℝ)

lemma optimize (p k : ℕ) (hp : 1 < (p:ℝ)) :
    ((k:ℝ)+1)^(2*p) ≤ (2*u p)^(2*p) * (p:ℝ)^(k+1) := by
  have hl : 0 < log p := log_pos hp
  have pp : (0:ℝ)<p := by linarith
  let x : ℝ := ((k:ℝ)+1)*log p/(2*p)
  have eq : (2*u p)*x = (k:ℝ)+1 := by unfold x u; field_simp
  have h : (k:ℝ)+1 ≤ (2*u p)*exp x := by
    rw [← eq]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp x]) (by unfold u;positivity)
  have v : exp x ^ (2*p) = (p:ℝ)^(k+1) := by
    rw [← exp_nat_mul,show ((2*p:ℕ):ℝ)*x=((k+1:ℕ):ℝ)*log p by
      unfold x;push_cast;field_simp,exp_nat_mul,exp_log pp]
  rw [← v, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

lemma single_hi {p k : ℕ} (hp : 1 < (p:ℝ)) (hk : k ≤ p) :
    ((c (2*p) k * w (p-k) : ℕ):ℝ) ≤ (32 * scale p)^p * p := by
  have a := Nat.mul_le_mul (top (2*p) k) (whi (show p-k≤p by omega))
  have b : ((c (2*p) k * w (p-k) : ℕ):ℝ) ≤
      2^(2*p)*((k:ℝ)+1)^(2*p)*(2*p)^(p-k) := by exact_mod_cast a
  have d : (2:ℝ)^(p-k) ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by omega)
  apply b.trans
  rw [mul_pow (2:ℝ) (p:ℝ)]
  calc
    _ ≤ 2^(2*p)*((2*u p)^(2*p)*(p:ℝ)^(k+1))*(2^p*(p:ℝ)^(p-k)) := by
      have hu : 0 < u p := div_pos (by linarith) (log_pos hp)
      gcongr
      exact optimize p k hp
    _ = (2:ℝ)^(2*p)*(2*u p)^(2*p)*2^p*((p:ℝ)^(p-k)*p^k)*p := by ring
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel hk,pow_mul,pow_mul,← mul_pow,← mul_pow,
        ← mul_pow]
      unfold scale
      ring
theorem upper (p : ℕ) (hp : 1 < (p:ℝ)) : (A p:ℝ) ≤ (128*scale p)^p := by
  rw [rewriteA, Nat.cast_sum]
  have hu : 0 < u p := div_pos (by linarith) (log_pos hp)
  have hs : 0 ≤ scale p := by unfold scale; positivity
  apply (sum_le_sum (s := range (p+1)) (fun k hk =>
    single_hi hp (Nat.le_of_lt_succ (mem_range.mp hk)))).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  have d : ((p+1:ℕ):ℝ) ≤ 2^p := by exact_mod_cast (show p+1≤2^p from Nat.lt_two_pow_self)
  have f : (p:ℝ) ≤ 2^p := by push_cast at d;linarith
  calc
    _ ≤ 2^p*((32*scale p)^p*2^p) := by gcongr
    _ = _ := by rw [← mul_pow,← mul_pow];ring
end
end Simsun
