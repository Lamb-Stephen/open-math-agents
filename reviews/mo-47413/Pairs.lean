import Recursion
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace Pack
open Finset Polynomial
abbrev EndPt (n : ℕ) := Fin n × Bool
variable {n N : ℕ}

def site (p : EndPt n) : Site (Fin n) := (p.1, if p.2 then p.1.val+1 else 0)
def tests (n : ℕ) : Finset (EndPt n × EndPt n) :=
  univ.filter fun e => e.1.1 < e.2.1

noncomputable def answer (n : ℕ) : ℤ[X] := formula univ site (tests n).toList

def endpoint [NeZero N] (x : Fin n → ZMod N) (p : EndPt n) :=
  if p.2 then x p.1 + (p.1.val+1 : ℕ) else x p.1

open Classical in
noncomputable def alpha (n N : ℕ) [NeZero N] :=
  (univ.filter fun x : Fin n → ZMod N => Function.Injective (endpoint x)).card

lemma setup (h : (n+1).choose 2 < N) :
    valid univ (@site n) (fun i => i.val+1) N := by
  constructor
  · rw [Nat.choose_two_right] at h
    have t := sum_range_add (fun i => i) 1 n
    simp only [sum_range_id, sum_range_one, zero_add, Nat.add_comm 1] at t
    rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
    omega
  intro a
  simp only [site,mem_univ,true_and]
  split <;> omega

lemma endpoint_eq [NeZero N] (x : Fin n → ZMod N) (a : EndPt n) :
    value x (site a) = endpoint x a := by
  simp [value,site,endpoint];split <;> simp

lemma same_site {a b : EndPt n} (h : (site a).1 = (site b).1)
    (e : (site a).2 = (site b).2) : a = b := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  change i = j at h
  subst j
  cases u <;> cases v <;> simp_all [site]

theorem main [NeZero N] (h : (n+1).choose 2 < N) :
    eval (N:ℤ) (answer n) = (alpha n N : ℤ) := by
  classical
  unfold answer alpha
  rw [polynomial _ _ _ _ (setup h)]
  congr 2
  ext x
  rw [mem_good,mem_filter]
  simp only [inside,mem_univ,not_true_eq_false,IsEmpty.forall_iff,implies_true,true_and]
  constructor
  · intro hc a b eq
    rw [← endpoint_eq, ← endpoint_eq] at eq
    rcases lt_trichotomy a.1 b.1 with lt|e|gt
    · exact False.elim (hc (a,b) (by simp [tests,lt]) eq)
    · exact same_site e ((distinct_test (setup h) e x).mp eq)
    · exact False.elim (hc (b,a) (by simp [tests,gt]) eq.symm)
  · intro inj e he eq
    rw [endpoint_eq,endpoint_eq] at eq
    have hh := (mem_filter.mp (mem_toList.mp he)).2
    exact (ne_of_lt hh) (congrArg Prod.fst (inj eq))

end Pack
