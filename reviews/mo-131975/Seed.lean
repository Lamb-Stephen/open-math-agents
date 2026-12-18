import Isolation
import Functional
namespace Smooth
open Finset
noncomputable section

open scoped ContDiff
variable {R n k : ℕ}
def seed (R : ℕ) (x : ℝ) := B (64*R*x-2)
def anchor (R : ℕ) : ℝ := 1/(32*R)
lemma seed_smooth (R : ℕ) : ContDiff ℝ ∞ (seed R) :=
  B.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma seed_small (R : ℕ) (x : ℝ) : |seed R x| ≤ 1 := by
  unfold seed; rw [abs_of_nonneg B.nonneg]; exact B.le_one
lemma seed_peak (p : 0<R) : seed R (anchor R) = 1 := by
  have h : (0:ℝ)<R := by positivity
  unfold seed anchor
  rw [show 64*(R:ℝ)*(1/(32*R))-2=0 by field_simp <;> ring,B0]
lemma seed_zone (p : 0<R) {x : ℝ} (h : seed R x ≠ 0) :
    0<x ∧ 16*(R:ℝ)*x<1 ∧ x<1/16 := by
  have r : (1:ℝ) ≤ R := by exact_mod_cast p
  have a : |64*(R:ℝ)*x-2| < 1 := far h
  obtain ⟨u,v⟩ := abs_lt.mp a
  have z : 0<x := by nlinarith
  exact ⟨z,by linarith,by nlinarith⟩

lemma seed_miss (p : 0<R) (m : 0<n) (lt : n<R) (j : ℕ) :
    seed R ((j:ℝ)/n) = 0 := by
  by_contra! h
  obtain ⟨a,b,_⟩ := seed_zone p h
  have q : 1 ≤ j := by by_contra! v; rw [show j=0 by omega,Nat.cast_zero,zero_div] at a; exact lt_irrefl _ a
  have np : (0:ℝ)<n := by positivity
  rw [← mul_div_assoc,div_lt_iff₀ np,one_mul] at b
  have t : (n:ℝ)<R := by exact_mod_cast lt
  nlinarith [show (1:ℝ) ≤ j by exact_mod_cast q]

lemma seed_early (p : 0<R) (hn : large n) (s : Site n k) : early n k (seed R) := by
  intro j h
  have u := (seed_zone p h).2.2
  have np : (0:ℝ)<n := by exact_mod_cast large_pos hn
  rw [div_lt_iff₀ np] at u
  apply seed_gap hn s
  exact_mod_cast (show 8*(j:ℝ) ≤ n by linarith)

lemma pulse_zone (hn : large n) (s : Site n k) {x : ℝ} (h : pulse n k x ≠ 0) :
    1/16 < x ∧ x < 1/2 := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast large_pos hn
  have b : (1000:ℝ) ≤ n := by linarith [(margin hn).1,(margin hn).2]
  obtain ⟨u,v⟩ := site_pos hn s
  have w : 4*(k:ℝ) ≤ n := by exact_mod_cast v
  have r : |4*(n:ℝ)^2*x-4*n*k| < 1 := far h
  obtain ⟨a,c⟩ := abs_lt.mp r
  have np : 0 < (n:ℝ) := by linarith
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg (n:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left u np.le]
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg (n:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left w np.le]
end
end Smooth
