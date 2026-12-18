import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Relu
open Matrix Finset
noncomputable section
abbrev V (m : ℕ) := Fin m → ℝ
abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n r : ℕ}

def commutator (U : M r m) (X : M m n) : M r n :=
  (U * X).map (fun t => max t 0) - U * X.map (fun t => max t 0)

def side (u x : V m) := ∑ i, u i * max (x i) 0
def value (u x : V m) := -min (side u x) (side u (-x))

lemma entry (U : M r m) (X : M m n) (i : Fin r) (j : Fin n) :
    commutator U X i j = value (U i) (fun l => X l j) := by
  let x := fun l => X l j
  have e : (U * X) i j = side (U i) x - side (U i) (-x) := by
    rw [mul_apply,side,side,← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rw [Pi.neg_apply,← mul_sub]
    change _ * x l = _
    rcases le_total (x l) 0 with a|a
    · rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  change max ((U * X) i j) 0 - side (U i) x = -min (side (U i) x) (side (U i) (-x))
  rw [e]
  rcases le_total (side (U i) x) (side (U i) (-x)) with a|a
  · rw [min_eq_left a,max_eq_right (sub_nonpos.mpr a),zero_sub]
  · rw [min_eq_right a,max_eq_left (sub_nonneg.mpr a)];ring

def loss (u b : V m) := ∑ i, max (-u i) 0 * b i
def gain (u b : V m) (s : Finset (Fin m)) := ∑ i, if i ∈ s then max (u i) 0 * b i else 0
def balance (u b : V m) (s : Finset (Fin m)) := min (gain u b s) (gain u b sᶜ)
def best (u b : V m) := univ.sup' univ_nonempty (balance u b)
def Box (b x : V m) := ∀ i, |x i| ≤ b i

lemma bounded {b x : V m} (h : Box b x) : Box b (-x) := fun i => by simpa using h i

lemma witness (u b : V m) : ∃ s, best u b = balance u b s := by
  obtain ⟨s,_,h⟩ := exists_mem_eq_sup' univ_nonempty (balance u b)
  exact ⟨s,h⟩
end
end Relu
