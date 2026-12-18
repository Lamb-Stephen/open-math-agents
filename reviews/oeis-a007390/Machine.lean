import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

namespace Cycle
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State := Bool × Bool × Bool × Bool

inductive Kind | plain | third | tight deriving DecidableEq
open Kind

def shift (s : State) (b : Bool) : State := (s.2.1,s.2.2.1,s.2.2.2,b)

def legal (k : Kind) (s : State) (z : Bool) : Bool :=
  let (a,b,c,d) := s
  !(a && b) && (k != third || ((a || b || c) && (a || b || d || z)))

def price (k : Kind) (s : State) : ℕ :=
  if k == tight && !s.1 && !s.2.1 then 1 else 0

def paths (k : Kind) (t : State) : ℕ → ℕ → State → ℕ
  | 0,_,s => if s == t then 1 else 0
  | n+1,r,s =>
    let branch := fun b => if legal k s b && price k s ≤ r
      then paths k t n (r-price k s) (shift s b) else 0
    branch false + branch true

def total (k : Kind) (n : ℕ) := ∑ s : State, paths k s n 1 s

def over (f : State → Bool) : Bool :=
  [false,true].all fun a => [false,true].all fun b =>
    [false,true].all fun c => [false,true].all fun d => f (a,b,c,d)

theorem over_all {f : State → Bool} (h : over f) (s : State) : f s := by
  unfold over at h
  simp only [List.all_eq_true] at h
  have e (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  exact h _ (e _) _ (e _) _ (e _) _ (e _)

def test (f : ℕ → State → State → Bool) :=
  over fun s => over fun t => f 0 s t && f 1 s t

theorem tested {f : ℕ → State → State → Bool} (h : test f) (r : ℕ) (hr : r ≤ 1) (s t : State) :
    f r s t := by
  have z := Bool.and_eq_true_iff.mp (over_all (over_all h s) t)
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact z.1
  · exact z.2

def addUp (f : State → ℕ) : ℕ :=
  let g := fun (h : Bool → ℕ) => h true + h false
  g fun a => g fun b => g fun c => g fun d => f (a,b,c,d)

theorem add_up (f : State → ℕ) : ∑ s : State, f s = addUp f := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,addUp]


end Cycle
