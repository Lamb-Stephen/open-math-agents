import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Narrow
open Polynomial
def dd (x : ℕ → ℤ) (f : ℤ → ℚ) : ℕ → ℕ → ℚ
  | 0, i => f (x i)
  | n+1, i => (dd x f n (i+1) - dd x f n i) / (x (i+n+1) - (x i:ℚ))

lemma rule (x : ℕ → ℤ) (h : StrictMono x) (a c : ℤ) (f : ℤ → ℚ) (n i : ℕ) :
    dd x (fun t => c + (t-a:ℚ)*f t) (n+1) i =
      dd x f n (i+1) + (x i-a:ℚ)*dd x f (n+1) i := by
  have g (n i : ℕ) : (x (i+n+1):ℚ) - x i ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast h (show i<i+n+1 by omega)))
  induction n generalizing i with
  | zero =>
    simp only [dd,Nat.add_zero]
    field_simp [g 0 i]
    ring
  | succ n ih =>
    have step (m j) : dd x f (m+1) j = (dd x f m (j+1) - dd x f m j) /
        (x (j+m+1) - (x j:ℚ)) := by rw [dd]
    rw [dd,ih (i+1),ih i,step (n+1) i,step n (i+1)]
    have b := g n (i+1)
    have z := g (n+1) i
    rw [show i+(n+1)+1=i+1+n+1 by omega] at z ⊢
    field_simp
    ring

lemma leading (x : ℕ → ℤ) (h : StrictMono x) (n i : ℕ) (P : ℤ[X]) (d : P.natDegree=n) :
    dd x (fun t => ((P.eval t : ℤ):ℚ)) n i = P.leadingCoeff := by
  induction n generalizing i P with
  | zero =>
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp d
    rw [dd,eval_C,leadingCoeff_C]
  | succ n ih =>
    let a := x i
    let Q := P /ₘ (X - C a)
    have e : Q.natDegree = n := by
      unfold Q
      rw [natDegree_divByMonic P (monic_X_sub_C a),natDegree_X_sub_C,d];omega
    have u : Q.leadingCoeff = P.leadingCoeff := by
      apply leadingCoeff_divByMonic_of_monic (monic_X_sub_C a)
      have z : P ≠ 0 := by intro z;rw [z,natDegree_zero] at d;omega
      rw [degree_X_sub_C, degree_eq_natDegree z,d]
      exact_mod_cast (show 1 ≤ n+1 by omega)
    have v : C (P.eval a) + (X-C a)*Q = P := by
      rw [← modByMonic_X_sub_C_eq_C_eval]
      exact modByMonic_add_div _ _
    have w : (fun t : ℤ => ((P.eval t : ℤ):ℚ)) =
        (fun t : ℤ => ((P.eval a : ℤ):ℚ)+(t-a:ℚ)*((Q.eval t : ℤ):ℚ)) := by
      ext t
      have z := congrArg (eval t) v
      simp only [eval_add, eval_C,eval_mul,eval_sub,eval_X] at z
      exact_mod_cast z.symm
    rw [w,rule x h,ih (i+1) Q e,u]
    simp [a]
end Narrow
