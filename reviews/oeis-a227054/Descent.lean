import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Tri

def U (s : ℤ) : ℕ → ℤ
| 0 => 0
| 1 => 1
| r+2 => 2*s*U s (r+1) - U s r

def norm (s x y : ℤ) := x^2+y^2-2*s*x*y

lemma next (s x y : ℤ) : norm s (2*s*x-y) x = norm s x y := by
  unfold norm
  ring

lemma orbit (s : ℤ) (hs : 3 ≤ s) (r : ℕ) :
    0 ≤ U s r ∧ U s r < U s (r+1) ∧ norm s (U s (r+1)) (U s r) = 1 := by
  induction r with
  | zero => norm_num [U,norm]
  | succ r ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [show U s (r+2)=2*s*U s (r+1)-U s r by rw [U],next]
    exact ⟨by linarith,by nlinarith, c⟩

lemma bound (s : ℤ) (hs : 3 ≤ s) (r : ℕ) :
    2*s + r ≤ U s (r+2) := by
  induction r with
  | zero => simp [U]
  | succ r ih =>
    have := (orbit s hs (r+2)).2.1
    change 2*s + ((r+1:ℕ):ℤ) ≤ U s (r+2+1)
    omega

lemma descend (s x y : ℤ) (hy : 0 ≤ y) (hlt : y < x) (h : norm s x y = 1) :
    ∃ r : ℕ, x = U s (r+1) ∧ y = U s r := by
  by_cases z : y = 0
  · subst y
    simp [norm] at h
    exact ⟨0,by rw [U];omega,rfl⟩
  let w := 2*s*y-x
  have p : x*w = y^2-1 := by
    unfold norm at h
    unfold w
    linear_combination -h
  have hw : 0 ≤ w := by
    by_contra! he
    have := mul_neg_of_pos_of_neg (show 0<x by omega) he
    nlinarith [show 1 ≤ y by omega]
  have lt : w < y := by
    by_contra! he
    have := mul_le_mul_of_nonneg_left he (show 0 ≤ x by omega)
    nlinarith
  have e : norm s y w = 1 := by
    unfold norm w
    unfold norm at h
    linear_combination h
  obtain ⟨r,a,b⟩ := descend s y w hw lt e
  exact ⟨r+1,by rw [U,← a,← b];unfold w;ring,a⟩
termination_by x.toNat
decreasing_by omega
end Tri
