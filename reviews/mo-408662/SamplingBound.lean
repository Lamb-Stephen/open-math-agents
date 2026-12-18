import PairBound
import Pad
import Grid
import Mathlib.RingTheory.RootsOfUnity.Complex
namespace Sampling
noncomputable section

theorem dataBound {n : ℕ} (hn : 0<n) (c : ℕ → ℂ) :
    ∃ (s : Fin n → ℝ) (t : Fin (n+n) → ℝ),
      spectrum n (old c) s ∧ spectrum (2*n) c t ∧
      ∀ k, |t k - padded s k| ≤ variation (2*n) c / Real.sqrt 2 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2*n:ℕ):ℂ))
  have h : IsPrimitiveRoot ζ (2*n) := Complex.isPrimitiveRoot_exp _ (by omega)
  let e := perm (original n c ζ)
  have u := coarse hn c h
  refine ⟨_,_,u,finer hn c h e,?_⟩
  intro k
  have b := stable (paired hn c ζ h.pow_eq_one e) k
  change |desc _ k - desc (padded (desc (original n c ζ))) k| ≤ _ at b
  rw [pad_sorted u.1 u.2.1] at b
  exact b

theorem signal {n : ℕ} (hn : 0<n) (F : ℝ → ℂ) {T L : ℝ} (ht : 0 ≤ T)
    (h : smoothBound F T L) :
    ∃ (s : Fin n → ℝ) (t : Fin (n+n) → ℝ),
      spectrum n (grid F T n) s ∧ spectrum (2*n) (grid F T (2*n)) t ∧
      ∀ k, |t k - padded s k| ≤ (L*T+‖F 0-F T‖) / Real.sqrt 2 := by
  obtain ⟨s,t,p,q,r⟩ := dataBound hn (grid F T (2*n))
  rw [nested F T hn] at p
  exact ⟨s,t,p,q,fun k => (r k).trans (div_le_div_of_nonneg_right
    (grid_bound F ht h (by omega)) (Real.sqrt_nonneg _))⟩
end
end Sampling
