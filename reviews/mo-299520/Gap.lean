import Pair
open Real Set Filter Topology
namespace Damping
variable {A C k : ℝ}
theorem gap (hk : 0 < k) (hC : 0 < C) (h : k^2 < 4*C*A) :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ ∀ B : ℝ, B + d*(2*L) ≤ A + C*(J k L * B)^2 := by
  have g : Tendsto (J k) atTop (𝓝 (1/k)) := by
    have f : Tendsto (fun x : ℝ => -(k*x)) atTop atBot :=
      by
        apply tendsto_atBot.2
        intro r
        filter_upwards [eventually_ge_atTop (-r/k)] with x hx
        rw [div_le_iff₀ hk] at hx
        linarith
    have e := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_exp_atBot.comp f)
    unfold J
    simpa [Function.comp_def] using e.div_const k
  have a : 1 < 4*C*A*(1/k)^2 := by
    rw [div_pow,one_pow,← mul_div_assoc, mul_one,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨L,hL,b⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_const_nhds.mul (g.pow 2)).eventually (lt_mem_nhds a))).exists
  change 1 < 4*C*A*J k L^2 at b
  let q := C * J k L^2
  have eq : 1 < 4*q*A := by unfold q;linarith
  have hq : 0 < q := lt_of_le_of_ne (mul_nonneg hC.le (sq_nonneg _))
    (by intro z;rw [← z] at eq;norm_num at eq)
  have c : 1/(4*q) < A := by rw [div_lt_iff₀ (by positivity)];linarith
  refine ⟨L,(A-1/(4*q))/(2*L),hL,by have := sub_pos.mpr c; positivity,?_⟩
  intro B
  rw [div_mul_cancel₀ _ (by positivity),show C*(J k L*B)^2=q*B^2 by unfold q;ring]
  have u : B-q*B^2 ≤ 1/(4*q) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*q*B-1)]
  linarith
end Damping
