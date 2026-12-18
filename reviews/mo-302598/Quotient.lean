import Orbits
import Mathlib.Algebra.Module.NatInt
namespace Molien
open Finset

lemma unique {n x y} (hn : n%2=1) (h : x ∈ reps n) (g : y ∈ reps n) (a : y ∈ orbit x) :
    y=x := by
  have z := diff hn h
  have p := (mem_filter.mp g).2
  simp only [orbit,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl|rfl <;> simp only [r,s,t,pick] at p <;> first | rfl | omega

lemma four {n x} (hn : n%2=1) (h : x ∈ reps n) : (orbit x).card = 4 := by
  have z := diff hn h
  have a : x ∉ ({r x,s x,t x} : Finset E) := by
    rcases x with ⟨a,b,c,d⟩
    simp only [mem_insert,mem_singleton,r,s,t,Prod.mk.injEq] at *
    omega
  have b : r x ∉ ({s x,t x} : Finset E) := by
    rcases x with ⟨a,b,c,d⟩
    simp only [mem_insert,mem_singleton,r,s,t,Prod.mk.injEq] at *
    omega
  have c : s x ∉ ({t x} : Finset E) := by
    rcases x with ⟨a,b,c,d⟩
    simp only [mem_singleton,s,t,Prod.mk.injEq] at *
    omega
  rw [orbit,card_insert_of_notMem a,card_insert_of_notMem b,card_insert_of_notMem c,card_singleton]

lemma distinct {n x y z} (hn : n%2=1) (h : x ∈ reps n) (g : y ∈ reps n)
    (a : z ∈ orbit x) (b : z ∈ orbit y) : y=x := by
  apply unique hn h g
  rw [← orbit_eq a,orbit_eq b]
  exact refl _

theorem number {n : ℕ} (hn : n%2=1) :
    12*(reps n).card = (n+1)*((n+1)^2+2) := by
  have u : permitted n = (reps n).biUnion orbit := by
    ext x
    rw [mem_biUnion]
    exact ⟨exists_pick hn,fun ⟨y,g,a⟩ => perm (mem_filter.mp g).1 a⟩
  have d : (↑(reps n) : Set E).PairwiseDisjoint orbit := by
    intro x hx y hy ne
    exact disjoint_left.mpr (fun _ a b => ne (distinct hn hy hx b a))
  have t := count n (by omega)
  rw [u,card_biUnion d,sum_congr rfl (fun i hi => four hn hi),sum_const,smul_eq_mul] at t
  linarith
end Molien
