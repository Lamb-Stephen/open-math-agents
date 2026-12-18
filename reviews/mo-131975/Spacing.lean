import Sites
import Mathlib.Data.Nat.Sqrt
namespace Smooth
open Finset
noncomputable section

variable {n m k l j : ℕ}
lemma root_gap (h : 2*n ≤ m) :
    4*(n:ℝ)*Real.sqrt m ≤ 3*(m:ℝ)*Real.sqrt n := by
  have a := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))
  have b := Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ))
  have q : 2*(n:ℝ) ≤ m := by exact_mod_cast h
  have v : 4*Real.sqrt n ≤ 3*Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have z := mul_le_mul_of_nonneg_right v (show 0 ≤ Real.sqrt n*Real.sqrt m by positivity)
  nlinarith [congrArg (fun x => x*Real.sqrt m) a,congrArg (fun x => x*Real.sqrt n) b]

lemma nroot (m : ℕ) : (m.sqrt:ℝ) ≤ Real.sqrt m :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' m)

lemma spacing (hn : large n) (sn : Site n k) (sm : Site m l) (big : 2*n≤m)
    (bound : j*n ≤ (k+1)*m) : j+m.sqrt ≤ l := by
  have np : (0:ℝ)<n := by exact_mod_cast large_pos hn
  have a : (j:ℝ)*n ≤ (k+1:ℝ)*m := by exact_mod_cast bound
  have b := mul_le_mul_of_nonneg_right sn.2.2 (Nat.cast_nonneg (α:=ℝ) m)
  have c := mul_le_mul_of_nonneg_right sm.2.1 np.le
  have g := mul_le_mul_of_nonneg_right (root_gap big) Apos.le
  have w := mul_le_mul_of_nonneg_right (margin hn).1 (Nat.cast_nonneg (α:=ℝ) m)
  have t : (m.sqrt:ℝ) ≤ A * Real.sqrt m :=
    (nroot m).trans (le_mul_of_one_le_left (by positivity) A1)
  have e : (j:ℝ)+m.sqrt ≤ l := by
    apply le_of_mul_le_mul_right _ np
    linarith [mul_le_mul_of_nonneg_right t np.le]
  exact_mod_cast e

lemma seed_gap (hm : large m) (sm : Site m l) (bound : 8*j ≤ m) : j + m.sqrt ≤ l := by
  obtain ⟨u,v⟩ := margin hm
  have a : (m.sqrt:ℝ) ≤ A*Real.sqrt m :=
    (nroot m).trans (le_mul_of_one_le_left (by positivity) A1)
  have b : 8*(j:ℝ) ≤ m := by exact_mod_cast bound
  have r : (j:ℝ)+m.sqrt ≤ l := by linarith [sm.2.1]
  exact_mod_cast r
end
end Smooth
