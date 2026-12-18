import Rays
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Closing
open Matrix Finset
variable {n m : ℕ}

lemma isolate (f : V n) :
    (∀ d : V n, (∀ j, 0 < d j) → 0 ≤ ∑ j, d j * f j) ↔ ∀ j, 0 ≤ f j := by
  constructor
  · intro h i
    by_contra! a
    have b : 0 ≤ ∑ j, f j := by simpa using h (fun _ => 1) (by intro; norm_num)
    let t := ((∑ j, f j) + 1) / (-f i)
    have ht : 0 < t := div_pos (by linarith) (by linarith)
    have ht' : t*(-f i) = (∑ j, f j) + 1 := div_mul_cancel₀ _ (by linarith)
    have c := h (fun j => 1 + if j=i then t else 0)
      (by intro j;split <;> linarith)
    simp only [add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      mem_univ,if_true] at c
    linarith
  · intro a d hd
    exact sum_nonneg (fun j _ => mul_nonneg (hd j).le (a j))

def safe (A : M n m) (C : M m n) :=
  ∀ d : V m, (∀ j, 0 < d j) → ∀ x : V n, 0 ≤ x ⬝ᵥ ((A * diagonal d * C) *ᵥ x)

lemma separate (A : M n m) (C : M m n) :
    safe A C ↔ ∀ i, test (fun j => A j i) (C i) := by
  have eq (x : V n) (d : V m) :
      x ⬝ᵥ ((A * diagonal d * C) *ᵥ x) =
        ∑ i, d i * (((fun j => A j i) ⬝ᵥ x) * (C i ⬝ᵥ x)) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    change (x ⬝ᵥ (fun j => A j i)) * (d i * (C i ⬝ᵥ x)) =
      d i * (((fun j => A j i) ⬝ᵥ x) * (C i ⬝ᵥ x))
    rw [dotProduct_comm x,mul_left_comm]
  constructor
  · intro h i x
    exact (isolate (fun j => ((fun l => A l j) ⬝ᵥ x)*(C j ⬝ᵥ x))).mp
      (by intro d hd;rw [← eq];exact h d hd x) i
  · intro h d hd x
    rw [eq]
    exact (isolate _).mpr (fun i => h i x) d hd
end Closing
