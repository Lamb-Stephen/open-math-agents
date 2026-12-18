import Gap
open Real Set Filter Topology
namespace Damping
variable {A C k : ℝ}

theorem unbounded (hk : 0 < k) (hC : 0 < C) (hA : 0 < A) (h : k^2 < 4*C*A) :
    ∃ p : ℝ → ℝ, Continuous p ∧ (∀ t, 0 ≤ p t) ∧
      (∀ t, 0 ≤ t → p t ≤ A + C * I k p t) ∧ Tendsto p atTop atTop := by
  obtain ⟨L,d,hL,hd,hgap⟩ := gap hk hC h
  let p := fun t : ℝ => A + d * max 0 (t-2*L)
  have hp : Continuous p := by unfold p;fun_prop
  have hn (t) : 0 ≤ p t := by
    unfold p;exact add_nonneg hA.le (mul_nonneg hd.le (le_max_left _ _))
  have hm : Monotone p := by
    intro a b hab
    unfold p
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub hab le_rfl)) hd.le)
  refine ⟨p,hp,hn,?_,?_⟩
  · intro t ht
    by_cases b : t ≤ 2*L
    · have e : p t = A := by simp [p,max_eq_left (sub_nonpos.mpr b)]
      have z : 0 ≤ I k p t := nonneg k ht (fun u hu =>
        mul_nonneg (hn u) (nonneg k hu.1 (fun s _ => hn s)))
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg hC.le z)
    · have z := pairLow hk hL.le (le_of_not_ge b) hp.continuousOn (fun u _ => hn u)
        (hn (t-2*L)) (fun s hs => hm hs.1)
      apply le_trans _ (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left z hC.le))
      apply le_trans _ (hgap (p (t-2*L)))
      unfold p
      rw [max_eq_right (by linarith : 0 ≤ t-2*L)]
      linarith [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (t-2*L-2*L)) hd.le]
  · apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop ((r-A)/d+2*L)] with t ht
    have b : (r-A)/d ≤ max 0 (t-2*L) := le_trans (by linarith) (le_max_right _ _)
    rw [div_le_iff₀ hd] at b
    unfold p;linarith
end Damping
