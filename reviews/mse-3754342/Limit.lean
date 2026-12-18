import Numerator
namespace Decimal
open Filter Topology
noncomputable section

lemma rational (a b : ℕ) (hb : 0 < b) :
    ∃ q : ℚ, Tendsto (num a b) atTop (𝓝 (q:ℝ)) := by
  obtain ⟨N,p,hp,_,e⟩ := repeats a b hb
  let B (n : ℕ) := (10:ℝ)^p*num a b (n+p) - num a b n
  have c (n : ℕ) (hn : N ≤ n) : B n = B N := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      unfold B
      rw [show n+1+p=n+p+1 by omega,num,num,e n hn,
        show n+p+1=n+1+p by omega,pow_add (10:ℝ) (n+1) p]
      field_simp
      ring
  obtain ⟨x,t⟩ := converges a b
  have u : Tendsto B atTop (𝓝 (10^p*x-x)) :=
    ((t.comp (tendsto_add_atTop_nat p)).const_mul _).sub t
  have v : Tendsto B atTop (𝓝 (B N)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (c n hn).symm)
  have k := tendsto_nhds_unique u v
  let q := ((10:ℚ)^p*((A a b (N+p):ℚ)/10^(N+p))-(A a b N:ℚ)/10^N)/(10^p-1)
  refine ⟨q,?_⟩
  have l : 1 < (10:ℝ)^p := one_lt_pow₀ (by norm_num) hp.ne'
  have f : (q:ℝ) = x := by
    unfold q
    push_cast
    rw [div_eq_iff (by linarith : (10:ℝ)^p-1 ≠ 0)]
    unfold B at k
    rw [scale,scale] at k
    linarith
  rwa [f]
end
end Decimal
