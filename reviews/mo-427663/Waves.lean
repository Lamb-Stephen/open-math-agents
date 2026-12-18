import Mathlib.Algebra.BigOperators.Field
import Modes
namespace SeriesProblem
open Complex Finset Matrix
noncomputable section
variable {r : ℕ}

def waves (w : ℂ) (d : Fin r → ℂ) (n : ℕ) : ℂ :=
  ∑ i, d i * mode (freq w i.val) n

lemma waves_eigen (w : ℂ) (d : Fin r → ℂ) (n : ℕ) :
    HasSum (fun m => bin m n * waves w d (m+n)) (exp w * waves w d n) := by
  have h (i : Fin r) : HasSum (fun m => d i * (bin m n * mode (freq w i.val) (m+n)))
      (d i * (exp w * mode (freq w i.val) n)) := by
    simpa only [periodic] using (eigen (freq w i.val) n).mul_left (d i)
  unfold waves
  simp only [mul_sum, mul_left_comm (exp w) (d _), mul_left_comm (bin _ _) (d _)]
  exact hasSum_sum (fun i _ => h i)

theorem prescribe (w : ℂ) (b : Fin r → ℂ) :
    ∃ d : Fin r → ℂ, ∀ j : Fin r, waves w d j.val = b j := by
  let M := (vandermonde (fun i : Fin r => freq w i.val))ᵀ
  let v := fun j : Fin r => b j * j.val.factorial
  have hu : IsUnit M.det := by
    unfold M
    rw [isUnit_iff_ne_zero, det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr (distinct w r)
  let d := M⁻¹ *ᵥ v
  have h : M *ᵥ d = v := by
    rw [show d = M⁻¹ *ᵥ v from rfl, mulVec_mulVec, mul_nonsing_inv M hu, one_mulVec]
  refine ⟨d,fun j => ?_⟩
  have eq := congrFun h j
  simp only [mulVec, dotProduct, M, transpose_apply, vandermonde_apply, v] at eq
  unfold waves mode
  simp only [← mul_div_assoc, ← Finset.sum_div]
  apply (div_eq_iff (show (j.val.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _)).mpr
  rw [← eq]
  exact sum_congr rfl fun i _ => mul_comm _ _
end
end SeriesProblem
