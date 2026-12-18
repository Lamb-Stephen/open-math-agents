import Exclusion
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Runs
open Finset

def pattern (a b c d : ℕ) : Pool := Ico a b ∪ Ico c d

theorem bounds {a b c d n : ℕ} (g : b < c) (h : d < n) (u : c < d) :
    pattern a b c d ⊆ range (n-1) := by
  intro i hi
  simp only [pattern,mem_union,mem_Ico] at hi
  rw [mem_range]; omega

theorem distinct {a b c d w x y z : ℕ}
    (ab : a < b) (bc : b < c) (cd : c < d) (wx : w < x) (xy : x < y) (yz : y < z)
    (e : pattern a b c d = pattern w x y z) : a=w ∧ b=x ∧ c=y ∧ d=z := by
  have eq (i : ℕ) : (a ≤ i ∧ i < b ∨ c ≤ i ∧ i < d) ↔
      (w ≤ i ∧ i < x ∨ y ≤ i ∧ i < z) := by
    simpa only [pattern,mem_union,mem_Ico] using
      (show i ∈ pattern a b c d ↔ i ∈ pattern w x y z by rw [e])
  have h : a = w := by have := eq a; have := eq w; omega
  have k : b = x := by have := eq b; have := eq x; omega
  have l : c = y := by have := eq c; have := eq y; omega
  have m : d = z := by have := eq d; have := eq z; omega
  exact ⟨h,k,l,m⟩

abbrev Code := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

def codes (n : ℕ) : Finset Code :=
  (range n).sigma fun j => (range j).sigma fun r => (range r).sigma fun v => range v

def runset (n : ℕ) (p : Code) : Pool :=
  let ⟨j,r,v,u⟩ := p
  pattern u (u+(j-r)) (v+(j-r)) (v+(n-r))

theorem slot (n j r v u : ℕ) : (⟨j,r,v,u⟩ : Code) ∈ codes n ↔
    j < n ∧ r < j ∧ v < r ∧ u < v := by simp [codes]

theorem small {n : ℕ} {p : Code} (h : p ∈ codes n) : runset n p ⊆ range (n-1) := by
  obtain ⟨j,r,v,u⟩ := p
  rw [slot] at h
  exact bounds (by omega) (by omega) (by omega)

theorem one_code {n : ℕ} {p q : Code} (hp : p ∈ codes n) (hq : q ∈ codes n)
    (e : runset n p = runset n q) : p=q := by
  obtain ⟨j,r,v,u⟩ := p
  obtain ⟨k,s,y,x⟩ := q
  rw [slot] at hp hq
  simp only [runset] at e
  have eq := distinct (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e
  have a : j=k := by omega
  have b : r=s := by omega
  have c : v=y := by omega
  have d : u=x := by omega
  subst_vars
  rfl

theorem number {n : ℕ} {p : Code} (hp : p ∈ codes n) :
    n - (runset n p).card = p.2.1 := by
  obtain ⟨j,r,v,u⟩ := p
  rw [slot] at hp
  simp only [runset,pattern]
  rw [card_union_of_disjoint,Nat.card_Ico,Nat.card_Ico]
  · omega
  · apply disjoint_left.mpr
    intro i h g
    rw [mem_Ico] at h g
    omega

end Runs
