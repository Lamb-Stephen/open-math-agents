import Radical
import Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace Smooth
open Finset
noncomputable section

def large (n : ℕ) := 1000*A ≤ Real.sqrt n
def Site (n k : ℕ) :=
  n.Coprime k ∧ (n:ℝ)/4-100*A*Real.sqrt n ≤ k ∧ (k:ℝ) ≤ n/4-90*A*Real.sqrt n

lemma Apos : 0 < A := by linarith [A1]
lemma large_pos {n : ℕ} (h : large n) : 0<n := by
  by_contra! u
  rw [large,show n=0 by omega,Nat.cast_zero,Real.sqrt_zero] at h
  linarith [A1]

lemma margin {n : ℕ} (h : large n) :
    (1:ℝ) ≤ A*Real.sqrt n ∧ 1000*(A*Real.sqrt n) ≤ n := by
  unfold large at h
  have := A1
  constructor
  · exact one_le_mul_of_one_le_of_one_le A1 (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg n),
      Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))]

lemma find_site {n : ℕ} (h : large n) : ∃ k, Site n k := by
  obtain ⟨l,b⟩ := margin h
  let x := (n:ℝ)/4-100*A*Real.sqrt n
  let y := (n:ℝ)/4-90*A*Real.sqrt n
  have u := Nat.floor_le (show 0 ≤ x by unfold x;linarith)
  have v := Nat.lt_floor_add_one y
  have m : 2*(6:ℝ)^n.primeFactors.card < (⌊y⌋₊:ℝ)-⌊x⌋₊ := by
    unfold x y at *
    linarith [radical n (large_pos h)]
  obtain ⟨k,hx,hy,p⟩ := interval (large_pos h) _ _ m
  exact ⟨k,p,(Nat.lt_of_floor_lt hx).le, (Nat.le_floor_iff
    (show 0 ≤ y by unfold y;linarith)).mp hy⟩

lemma site_pos {n k : ℕ} (h : large n) (s : Site n k) :
    (n:ℝ)/8 ≤ k ∧ 4*k ≤ n := by
  obtain ⟨l,b⟩ := margin h
  constructor
  · linarith [s.2.1]
  · have r : 4*(k:ℝ) ≤ n := by linarith [s.2.2]
    exact_mod_cast r
end
end Smooth
