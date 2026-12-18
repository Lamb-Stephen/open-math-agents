import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace Pack
open Finset Polynomial
variable {ι E : Type} [DecidableEq ι] {N : ℕ}

abbrev Site (ι : Type) := ι × ℕ

def value (x : ι → ZMod N) (p : Site ι) := x p.1 + (p.2 : ZMod N)

def joinSite (p q r : Site ι) : Site ι :=
  if r.1 = p.1 then (p.1,r.2+q.2)
  else if r.1 = q.1 then (p.1,r.2+p.2)
  else r

def merge (p q : Site ι) (x : ι → ZMod N) (i : ι) :=
  if i = p.1 then x p.1 - (q.2 : ZMod N) else if i = q.1 then 0 else x i

def expand (p q : Site ι) (y : ι → ZMod N) (i : ι) :=
  if i = p.1 then y p.1 + (q.2 : ZMod N)
  else if i = q.1 then y p.1 + (p.2 : ZMod N) else y i

lemma expand_value (p q r : Site ι) (y : ι → ZMod N) :
    value (expand p q y) r = value y (joinSite p q r) := by
  by_cases a : r.1 = p.1
  · simp [expand,value,joinSite,a];ring
  by_cases b : r.1 = q.1
  · simp [expand,value,joinSite,b,show q.1 ≠ p.1 by grind];ring
  simp [expand,value,joinSite,a,b]

lemma tied {p q : Site ι} (ne : p.1 ≠ q.1) (y : ι → ZMod N) :
    value (expand p q y) p = value (expand p q y) q := by
  simp [value, expand, ne.symm]
  ring

lemma recover {p q : Site ι} (x : ι → ZMod N) (h : value x p = value x q) :
    expand p q (merge p q x) = x := by
  funext i
  unfold value at h
  by_cases a : i = p.1
  · simp [expand,merge,a]
  by_cases b : i = q.1
  · have neq : q.1 ≠ p.1 := by grind
    simp [expand,merge,b,neq]
    calc
      _ = x p.1 + (p.2 : ZMod N) - q.2 := by ring
      _ = x q.1 := by rw [h];ring
  simp [expand,merge,a,b]

lemma restore (p q : Site ι) (y : ι → ZMod N) (h : y q.1 = 0) :
    merge p q (expand p q y) = y := by
  funext i
  unfold merge expand
  split_ifs <;> simp_all

def inside (S : Finset ι) (x : ι → ZMod N) := ∀ i, i ∉ S → x i = 0

def clean (f : E → Site ι) (T : List (E × E)) (x : ι → ZMod N) :=
  ∀ e ∈ T, value x (f e.1) ≠ value x (f e.2)

lemma translate (p q : Site ι) (f : E → Site ι) (T : List (E × E)) (y : ι → ZMod N) :
    clean (joinSite p q ∘ f) T y ↔ clean f T (expand p q y) := by
  simp only [clean, Function.comp_apply, expand_value]

end Pack
