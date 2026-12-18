-- Adapted from open-math-agents mo-408662, @connoranderson and @Genbox
-- Apache 2.0. Extracted spectral and Fourier identities, changed imports and namespace.
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Sampling
open Matrix Polynomial Finset
open scoped BigOperators ComplexConjugate
noncomputable def hankel (n : ℕ) (c : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => c (i+j).val

noncomputable def transform (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range n, c j*z^j

theorem periodic_pow {w : ℂ} {n : ℕ} (h : w ^ n = 1) (k : ℕ) :
    w ^ (k % n) = w ^ k := by
  calc
    w ^ (k % n) = w ^ (k % n) * (w ^ n) ^ (k / n) := by simp [h]
    _ = w ^ k := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Reindexing a Hankel row by cyclic translation conjugates the Fourier vector. -/
theorem row_transform {n : ℕ} [NeZero n] (c : ℕ → ℂ) (i : Fin n)
    (w : ℂ) (hw : w ^ n = 1) :
    (∑ j : Fin n, c (i + j).val * w ^ j.val) =
      conj (w ^ i.val) * transform n c w := by
  have hwn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (NeZero.ne n)
  have hi : conj (w ^ i.val) * w ^ i.val = 1 := by
    rw [Complex.conj_mul', norm_pow, hwn]
    simp
  calc
    _ = ∑ j : Fin n, conj (w ^ i.val) * (c (i + j).val * w ^ (i + j).val) := by
      apply Finset.sum_congr rfl
      intro j _
      have hpow : w ^ (i + j).val = w ^ i.val * w ^ j.val := by
        change w ^ ((i.val + j.val) % n) = _
        rw [periodic_pow hw, pow_add]
      rw [hpow]
      calc
        _ = (conj (w ^ i.val) * w ^ i.val) * (c (i + j).val * w ^ j.val) := by rw [hi, one_mul]
        _ = _ := by ring
    _ = conj (w ^ i.val) * ∑ j : Fin n, c j.val * w ^ j.val := by
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
    _ = _ := by
      unfold transform
      exact congrArg (fun v => conj (w ^ i.val) * v)
        (Fin.sum_univ_eq_sum_range (fun j => c j * w ^ j) n)

theorem gram_spectrum (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ n) :
    ((hankel n c)ᴴ * hankel n c).charpoly =
      ∏ i : Fin n, (X - C ((‖transform n c (ζ ^ i.val)‖ ^ 2 : ℝ) : ℂ)) := by
  let : NeZero n := ⟨hn.ne'⟩
  let w (j : Fin n) : ℂ := ζ ^ j.val
  let H := hankel n c
  let V := (vandermonde w)ᵀ
  let W : Matrix (Fin n) (Fin n) ℂ := .of fun i j => conj (w j ^ i.val)
  let T (j : Fin n) : ℂ := transform n c (w j)
  let D (j : Fin n) : ℂ := (‖T j‖ ^ 2 : ℝ)
  have hw (j : Fin n) : w j ^ n = 1 := by
    rw [show w j = ζ ^ j.val from rfl, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hV : H * V = W * diagonal T := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact row_transform c i (w j) (hw j)
  have hW : Hᴴ * W = V * diagonal (fun j => conj (T j)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hrow := congrArg (starRingEnd ℂ) (row_transform c i (w j) (hw j))
    simp only [map_sum, map_mul, starRingEnd_apply,
      star_star] at hrow
    simpa only [H, W, V, T, conjTranspose_apply, hankel, Matrix.of_apply, transpose_apply,
      vandermonde, starRingEnd_apply, add_comm] using hrow
  have hD : diagonal (fun j => conj (T j)) * diagonal T = diagonal D := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    simpa only [D, Complex.ofReal_pow] using Complex.conj_mul' (T j)
  have hgram : (Hᴴ * H) * V = V * diagonal D := by
    rw [mul_assoc, hV, ← mul_assoc, hW, mul_assoc, hD]
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j h
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr hunit
  have hconj : Hᴴ * H = V * diagonal D * V⁻¹ := by
    rw [← hgram]
    exact (V.mul_nonsing_inv_cancel_right (Hᴴ * H) hunit).symm
  change (Hᴴ * H).charpoly = _
  rw [hconj, ← hU, charpoly_units_conj, charpoly_diagonal]

theorem sum_pair {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

/-- Separating the even and odd powers gives the two evaluations. -/
theorem split_transform (n : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    transform (2 * n) c z =
      transform n (fun i => c (2*i)) (z^2) + z * transform n (fun i => c (2*i+1)) (z^2) := by
  unfold transform
  rw [sum_pair, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [pow_mul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, pow_mul]
    ring

theorem split_neg (n : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    transform (2 * n) c (-z) =
      transform n (fun i => c (2*i)) (z^2) - z * transform n (fun i => c (2*i+1)) (z^2) := by
  rw [split_transform, neg_sq, neg_mul, sub_eq_add_neg]


end Sampling
