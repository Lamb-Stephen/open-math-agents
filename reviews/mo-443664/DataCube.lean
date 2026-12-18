import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Cube
open Finset
abbrev I := Fin 8
abbrev Mat (R : Type) := I → I → R

def dot (i j : I) : ℕ := (i.val%2)*(j.val%2) +
  (i.val/2%2)*(j.val/2%2) + (i.val/4%2)*(j.val/4%2)
def H (i j : I) : ℤ := (-1)^dot i j
def M : Mat ℤ := ![![3,0,0,0,0,0,0,0],![0,0,3,0,0,0,0,0],
  ![0,1,0,1,0,0,0,1],![0,1,0,1,0,1,0,0],
  ![0,0,0,1,1,0,1,0],![0,1,0,0,1,0,1,0],
  ![0,0,0,0,0,1,1,1],![0,0,0,0,1,1,0,1]]
def D : Mat ℤ := ![![3,0,0,0,0,0,0,0],![0,0,0,1,0,0,1,1],
  ![0,2,0,0,1,0,0,0],![0,0,1,1,0,0,0,1],
  ![0,0,0,0,2,1,0,0],![0,0,1,1,0,0,1,0],
  ![0,1,0,0,0,2,0,0],![0,0,1,0,0,0,1,1]]
def add8 (f : I → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
lemma eight (f : I → ℤ) : ∑ i, f i = add8 f := by
  simp [I,Fin.sum_univ_succ,add8]
  <;> ring

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
lemma transformCheck : ∀ i j, add8 (fun a => add8 fun b => H a i * H b j * M a b) = 8*D i j := by
  decide +kernel

def check (A : Mat ℤ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, add8 (A i) = 3) ∧ (∀ j, add8 (fun i => A i j) = 3)
lemma stochasticCheck : check M ∧ check D := by unfold check; decide +kernel
end Cube
