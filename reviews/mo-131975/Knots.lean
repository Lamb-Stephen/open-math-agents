import Functional
namespace Smooth
open Finset
noncomputable section

open scoped fwdDiff
-- Recursive definition from OMA mo-131975.
def dividedDifference (f nodes : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n+1, i =>
    (dividedDifference f nodes n (i+1) - dividedDifference f nodes n i) /
      (nodes (i+n+1) - nodes i)

def grid (n i : ℕ) := (i:ℝ)/n

lemma factor (n r : ℕ) : ∃ c : ℝ, ∀ (v : ℕ → ℝ) (i : ℕ),
    dividedDifference v (grid n) r i = c*(Δ_[1]^[r] v i) := by
  induction r with
  | zero => exact ⟨1,fun v i => by simp [dividedDifference]⟩
  | succ r ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c/((r+1:ℝ)/n),?_⟩
    intro v i
    rw [dividedDifference,h,h,Function.iterate_succ_apply', fwdDiff]
    unfold grid
    push_cast
    ring

lemma vanish {n : ℕ} {f : ℝ → ℝ} (h : L n f = 0) :
    dividedDifference (fun j => f ((j:ℝ)/n)) (fun j => (j:ℝ)/n) n 0 = 0 := by
  obtain ⟨c,p⟩ := factor n n
  have u : Δ_[1]^[n] (fun j : ℕ => f ((j:ℝ)/n)) 0 = L n f := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp [L,weight,zsmul_eq_mul]
  change dividedDifference _ (grid n) n 0 = 0
  rw [p,u,h,mul_zero]
end
end Smooth
