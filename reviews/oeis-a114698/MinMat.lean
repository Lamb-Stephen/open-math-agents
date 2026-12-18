import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
namespace MinMat
open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
variable {n : ℕ}
def M (n : ℕ) : Mat n := Matrix.of fun i j => (↑(min i.val j.val) : ℚ)+1
def d (i : Fin n) : ℚ := if i.val+1 < n then 2 else 1
def D (n : ℕ) : Mat n := Matrix.of fun i j =>
  (if j = i then d i else 0) -
  (if h : 0 < i.val then if j = ⟨i.val-1,by omega⟩ then 1 else 0 else 0) -
  (if h : i.val+1 < n then if j = ⟨i.val+1,h⟩ then 1 else 0 else 0)

theorem row (A : Mat n) (i j : Fin n) :
    (D n * A) i j = d i * A i j -
      (if h : 0 < i.val then A ⟨i.val-1,by omega⟩ j else 0) -
      (if h : i.val+1 < n then A ⟨i.val+1,h⟩ j else 0) := by
  rw [Matrix.mul_apply]
  by_cases l : 0 < i.val <;> by_cases r : i.val+1 < n <;>
    simp [D,l,r,sub_mul,Finset.sum_sub_distrib,ite_mul]


theorem inverse (n : ℕ) : (M n)⁻¹ = D n := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [row,Matrix.one_apply]
  simp only [M,Matrix.of_apply, d,Fin.ext_iff,min_def]
  split_ifs <;> try omega
  all_goals
    try rw [Nat.cast_sub (by omega)]
    try rw [show i.val = j.val by omega]
    try rw [show i.val = 0 by omega]
    try rw [show i.val = j.val+1 by omega]
    try rw [show j.val = 0 by omega]
    push_cast
    ring

end MinMat
