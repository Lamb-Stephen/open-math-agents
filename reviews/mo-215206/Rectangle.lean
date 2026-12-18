import Boundary
import Strip
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}


lemma rectangles (q : Bool) (c : ℤ) (S : Finset (Grid m n)) (h : ∀ X ∈ S, Good q c X) :
    (∑ X ∈ S, cost q X) ≤ (3*base q^m)^n * (2+factor q)^m := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul];exact initial_bound q c S h
  | succ n ih =>
    have b := base0 q
    rw [pow_succ',mul_assoc]
    apply (strip_bound q c S h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ih
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact goodPrev (h X hx)

def limit (q : Bool) (m n : ℕ) := (3*base q^m)^n * (2+factor q)^m
lemma count (q : Bool) (c : ℤ) (S : Finset (Grid m n)) (h : ∀ X ∈ S, Good q c X) :
    (S.card:ℝ) ≤ limit q m n := by
  refine le_trans ?_ (rectangles q c S h)
  rw [show (S.card:ℝ) = ∑ _X ∈ S, (1:ℝ) by simp]
  refine sum_le_sum fun X hx => ?_
  unfold cost weight last
  exact one_le_prod (fun i _ => w1 q ((h X hx).2.1 (Fin.last n) i))

lemma sets (q : Bool) (c : ℤ) (S : Set (Grid m n)) (h : ∀ X ∈ S, Good q c X) :
    S.Finite ∧ (S.ncard:ℝ) ≤ limit q m n := by
  have t (T : Set (Grid m n)) (sub : T ⊆ S) (f : T.Finite) : (T.ncard:ℝ) ≤ limit q m n := by
    rw [Set.ncard_eq_toFinset_card _ f]
    exact count q c _ fun X hx => h X (sub (f.mem_toFinset.mp hx))
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨k,hk⟩ := exists_nat_gt (limit q m n)
    obtain ⟨T,sub,f,e⟩ := Set.Infinite.exists_subset_ncard_eq inf k
    have a := t T sub f
    rw [e] at a
    exact hk.not_ge a
  exact ⟨fin,t _ (Set.Subset.refl _) fin⟩
end
end Lattice
