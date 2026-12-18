import Recover
import Walsh
namespace Cube
open Finset
variable {X Y : Mat ℝ}

lemma sameTests (x : DS X) (y : DS Y)
    (p : ∀ i j, D i j = 0 → dual X i j = 0)
    (q : ∀ i j, D i j = 0 → dual Y i j = 0)
    (t : Test) (h : ok t) : evalTest X t = evalTest Y t := by
  cases t with
  | row i => simp [evalTest,coeff,ite_mul,x.rows,y.rows]
  | col j => simp [evalTest,coeff,ite_mul,x.cols,y.cols]
  | walsh i j =>
    have a := p i j h
    have b := q i j h
    unfold dual at a b
    simp only [evalTest,coeff,Int.cast_mul]
    linarith

theorem rigid (x : DS X) (p : ∀ i j, M i j = 0 → X i j = 0)
    (q : ∀ i j, D i j = 0 → dual X i j = 0) : X = scaled M := by
  have s : ∀ i j, M i j = 0 → scaled M i j = 0 := fun i j h => by simp [scaled,h]
  have t : ∀ i j, D i j = 0 → dual (scaled M) i j = 0 :=
    fun i j h => by rw [transform];simp [scaled,h]
  funext i j
  by_cases h : M i j = 0
  · rw [s i j h,p i j h]
  have v : 24*X i j = 24*scaled M i j := by
    rw [← recover X p i j h, ← recover (scaled M) s i j h]
    exact sum_congr rfl fun k _ => by rw [sameTests x feasible.1 q t _ (valid k)]
  linarith
end Cube
