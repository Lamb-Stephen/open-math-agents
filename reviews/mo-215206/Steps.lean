import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

abbrev D := Fin 3
def val (x : D) : ℤ := x.val - (1:ℤ)
def code (z : ℤ) : D := if z = -1 then 0 else if z = 0 then 1 else 2
lemma decode (z : ℤ) (h : |z| ≤ 1) : val (code z) = z := by
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold code
  split_ifs <;> norm_num [val] <;> omega

def factor (q : Bool) : ℝ := if q then 119/100 else 269/250
def base (q : Bool) : ℝ := if q then 219/100 else 463/200
def w (q : Bool) (z : ℤ) : ℝ :=
  if z=0 then factor q else if |z|≤1 then 1 else 0
def cell (q : Bool) (a : ℤ) (x y : D) : ℝ :=
  if q = true ∧ (1 < |a+val y| ∨ 1 < |val x-a|) then 0
  else w q (a+val y-val x)
def step (q : Bool) (a : ℤ) (u : D → ℝ) (x : D) :=
  ∑ y, cell q a x y * u y
def sq (u : D → ℝ) := ∑ x, (u x)^2
lemma w1 (q : Bool) {z : ℤ} (h : |z| ≤ 1) : 1 ≤ w q z := by
  unfold w;cases q <;> split_ifs <;> norm_num [factor] <;> contradiction
lemma w0 (q : Bool) (z : ℤ) : 0 ≤ w q z := by
  unfold w;cases q <;> split_ifs <;> norm_num [factor]
lemma cell0 (q : Bool) (a : ℤ) (x y : D) : 0 ≤ cell q a x y := by
  unfold cell;split
  · exact le_rfl
  · exact w0 _ _
lemma base0 (q : Bool) : 0 ≤ base q := by cases q <;> norm_num [base]
end
end Lattice
