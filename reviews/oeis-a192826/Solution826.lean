import MatrixSum
import Algebra
import Mathlib.Tactic.NormNum

namespace Cube
open Finset

noncomputable def a (n : ℕ) : ℤ := mti (n-1)

theorem two : a 2 = 4 := by
  have e : (moves 1).card = 1 := by decide
  have t := twice (∅ : V 1)
  norm_num at t
  rw [a,show 2-1=1 by decide,total,e]
  omega

theorem howroyd (n : ℕ) (h : 2 < n) : a n =
    2^(n-2) * (n:ℤ)^2 * (2 + 2^(n-1) - ((n-1).choose ((n-1)/2) : ℤ)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [a,Nat.add_sub_cancel,total,move_count (by omega),show m+1-2=m-1 by omega]
  have t : 2 * (transmission (∅ : V m) : ℤ) + (m+1:ℤ)*m.choose (m/2) =
      (m+1:ℤ)*2^m := by exact_mod_cast twice (∅ : V m)
  push_cast
  have p : (2:ℤ)^m = 2^(m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [p] at t
  rw [p]
  linear_combination 2^(m-1)*((m:ℤ)+1) * t

theorem agrees (n : ℕ) (h : 2 ≤ n) : a n = formula n := by
  unfold formula
  split
  · subst n; exact two
  · exact howroyd n (by omega)

theorem transport (n : ℕ) (h : 9 ≤ n) : residual a n = residual formula n := by
  unfold residual
  repeat rw [agrees _ (by omega)]

theorem main : a 2 = 4 ∧ residual a 9 = -1494421831680 ∧
    ∀ n : ℕ, 10 ≤ n → residual a n = 0 := by
  refine ⟨two,?_,?_⟩
  · rw [transport 9 le_rfl]
    decide
  · intro n h
    rw [transport n (by omega),algebra n h]

end Cube

#print axioms Cube.fibers
#print axioms Cube.quotient_edge
#print axioms Cube.distance
#print axioms Cube.twice
#print axioms Cube.howroyd
#print axioms Cube.main
