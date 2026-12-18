import Cubic
import Stable
import Words
namespace Ratio
open Filter Topology
noncomputable section

lemma large : 1 < L ∧ 1 < 0.20515*L := by
  obtain ⟨l,h,_,_,e⟩ := root
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.6956) h 3
  constructor <;> linarith

lemma whole : ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => v (3*n)/L^n) atTop (𝓝 c) := by
  obtain ⟨l,lo,hi,eq,cub⟩ := root
  have lp : 0 < l := by linarith
  let u := fun n : ℕ => v n/l^n
  let b := 1-1/l
  have bp : 0 < b := by unfold b; field_simp; linarith
  have bq : b ≤ 0.42 := by unfold b; field_simp; linarith
  have e (n : ℕ) : u (n+3) = (1-b)*u (n+2) + b*u n := by
    unfold u b
    rw [relation,pow_add,pow_add]
    field_simp
    linear_combination -v n*eq
  obtain ⟨u0,u1,u2⟩ := init
  obtain ⟨c,cp,lim⟩ := stability u b bp bq e (by simp [u,u0])
    (by simp only [u,u1]; positivity) (by simp only [u,u2]; positivity)
  refine ⟨c,cp,?_⟩
  have mul3 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (by intro n; omega) tendsto_id
  simpa only [Function.comp_def,u,pow_mul,cub] using lim.comp mul3
end
end Ratio
