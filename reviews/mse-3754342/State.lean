import Rounding
namespace Decimal
noncomputable section

lemma reduce (u v a n : ℕ) (z : ℤ) (hu : 0 < u) :
    ⌊approx u v a n z⌋%10 =
    ⌊(10:ℝ)*(↑(10^n%u:ℕ))*a*v/u+10*z*a*v/(u:ℝ)^2⌋%10 := by
  have eq : ((10^n%u:ℕ):ℝ) + (u:ℝ)*((10^n/u:ℕ):ℝ) = (10:ℝ)^n := by
    exact_mod_cast Nat.mod_add_div (10^n) u
  let c : ℤ := (10^n/u:ℕ)*a*v
  have h : approx u v a n z =
      (10:ℝ)*(↑(10^n%u:ℕ))*a*v/u+10*z*a*v/(u:ℝ)^2+((10*c:ℤ):ℝ) := by
    unfold approx c
    rw [pow_succ,← eq]
    generalize (10^n/u:ℕ) = r
    push_cast
    field_simp
    ring
  rw [h,Int.floor_add_intCast]
  omega

lemma stepZ (a b u v n : ℕ) :
    Z a b u v (n+1) = 10*Z a b u v n - v*digit (a/den a b n) (n+1) := by
  unfold Z
  rw [B,pow_succ]
  ring

lemma nextState (a b u v n m : ℕ) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (bn : 10*a*v^2 < 10^n) (bm : 10*a*v^2 < 10^m)
    (hn : ok a b u v n) (hm : ok a b u v m)
    (hz : Z a b u v n = Z a b u v m) (ht : 10^n%u=10^m%u) :
    Z a b u v (n+1) = Z a b u v (m+1) ∧ 10^(n+1)%u = 10^(m+1)%u := by
  constructor
  · rw [stepZ,stepZ]
    unfold digit
    rw [rounded a b u v n hb hu hv bn hn,rounded a b u v m hb hu hv bm hm,
      reduce u v a n _ hu,reduce u v a m _ hu,hz,ht]
  · rw [pow_succ,pow_succ, Nat.mul_mod,Nat.mul_mod (10^m) 10,ht]
end
end Decimal
