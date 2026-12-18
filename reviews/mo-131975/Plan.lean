import Seed
import Decay
namespace Smooth
open Finset
noncomputable section

open Filter
structure Plan where
  R : ℕ
  pos : 0<R
  K : ℕ → ℕ
  big : ∀ n, R ≤ n → large n
  site : ∀ n, R ≤ n → Site n (K n)
  tiny : ∀ n : ℕ, R ≤ n → limitA n ≤ 1/(n+1:ℝ)-1/(n+2:ℝ)

lemma exists_plan : Nonempty Plan := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((1000*A)^2)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (dom 3 4 (by norm_num))
  let R := m+l+1
  have big (n : ℕ) (hn : R≤n) : large n := by
    apply Real.le_sqrt_of_sq_le
    exact hm.le.trans (by exact_mod_cast (show m ≤ n by omega))
  have k (n : ℕ) : ∃ i, R ≤ n → Site n i := by
    by_cases h : R ≤ n
    · obtain ⟨i,p⟩ := find_site (big n h)
      exact ⟨i,fun _ => p⟩
    · exact ⟨0,fun p => False.elim (h p)⟩
  refine ⟨R,by omega,fun n => (k n).choose,big,fun n => (k n).choose_spec,?_⟩
  intro n h
  have e := hl n (by omega)
  unfold limitA
  rw [show 1/(n+1:ℝ)-1/(n+2:ℝ) = 1/((n+1:ℝ)*(n+2:ℝ)) by
    field_simp;ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  nlinarith [show 0 ≤ (n:ℝ)*(n+1)^2 by positivity]

namespace Plan
variable (g : Plan)
def coefficient (n : ℕ) (f : ℝ → ℝ) := if g.R ≤ n then amp n (g.K n) f else 0
def stage : ℕ → ℝ → ℝ
| 0 => seed g.R
| n+1 => fun x => stage n x + g.coefficient n (stage n) * pulse n (g.K n) x

def a (n : ℕ) := g.coefficient n (g.stage n)
lemma update (n : ℕ) (x : ℝ) : g.stage (n+1) x =
    g.stage n x + g.a n*pulse n (g.K n) x := by rw [stage];rfl
lemma idle {n : ℕ} (h : n < g.R) : g.a n = 0 := by simp [a,coefficient,not_le.mpr h]
end Plan
end
end Smooth
