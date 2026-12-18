import Growth
import Index
namespace Ratio
open Filter Topology
noncomputable section

theorem main :
    Tendsto (fun n : ℕ => (a (n+1):ℝ) / a n) atTop (𝓝 L) := by
  obtain ⟨c,hc,h⟩ := growth
  have e := (((h.comp (tendsto_add_atTop_nat 1)).div h hc.ne').mul_const L)
  rw [div_self hc.ne',one_mul] at e
  have p : 0 < L := by linarith [large.1]
  refine e.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply,Function.comp_apply,index]
  rw [div_div_div_comm,pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero n p.ne'),
      div_mul_cancel₀ _ p.ne']
#print axioms Ratio.growth
#print axioms Ratio.main
end
end Ratio
