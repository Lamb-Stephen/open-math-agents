import Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Intervals
import Mathlib.Algebra.BigOperators.Intervals

namespace Runs
open Finset
noncomputable section
open scoped Classical

/-- Exactly two nonempty maximal strings of consecutive increasing values.
An interval [a,b) of bonds encodes the entries a,a+1,...,b in that order. -/
def two (n : ℕ) (l : Word) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    ∀ i < n-1, bond i l ↔ (a ≤ i ∧ i < b) ∨ (c ≤ i ∧ i < d)

def words (n : ℕ) := (perms (range n)).filter (two n)
def count (n : ℕ) : ℤ := (words n).card

theorem recover {n : ℕ} {s t : Pool} (hs : s ⊆ range (n-1)) (ht : t ⊆ range (n-1))
    {l : Word} (u : l ∈ fiber n s) (v : l ∈ fiber n t) : s = t := by
  obtain ⟨_,a⟩ := mem_filter.mp u
  obtain ⟨_,b⟩ := mem_filter.mp v
  ext i
  by_cases h : i < n-1
  · exact (a i h).symm.trans (b i h)
  · exact iff_of_false (fun e => h (mem_range.mp (hs e))) (fun e => h (mem_range.mp (ht e)))

theorem split (n : ℕ) :
    words n = (codes n).biUnion fun p => fiber n (runset n p) := by
  ext l
  rw [words,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨hl,a,b,c,d,ab,bc,cd,dn,t⟩
    let r := n-(b-a)-(d-c)
    let j := n-(d-c)
    let v := c-(b-a)
    refine ⟨⟨j,r,v,a⟩,(slot _ _ _ _ _).mpr (by unfold j r v; omega),?_⟩
    apply mem_filter.mpr
    refine ⟨hl,?_⟩
    have x : a+(j-r) = b := by unfold j r; omega
    have y : v+(j-r) = c := by unfold j r v; omega
    have z : v+(n-r) = d := by unfold r v; omega
    simpa only [runset,pattern,x,y,z,mem_union,mem_Ico] using t
  · rintro ⟨⟨j,r,v,u⟩,hp,hl⟩
    rw [slot] at hp
    obtain ⟨g,t⟩ := mem_filter.mp hl
    refine ⟨g,u,u+(j-r),v+(j-r),v+(n-r),by omega,by omega,by omega,by omega,?_⟩
    simpa only [runset,pattern,mem_union,mem_Ico] using t

theorem pair_sum (r : ℕ) (z : ℤ) :
    (∑ v ∈ range r, ∑ _u ∈ range v, z) = (r.choose 2 : ℤ)*z := by
  simp only [sum_const,card_range,nsmul_eq_mul,← sum_mul]
  rw [← Nat.cast_sum,sum_range_id,Nat.choose_two_right]

theorem counting (n : ℕ) : count n = Formula.a n := by
  rw [count,split,card_biUnion,Nat.cast_sum]
  · have e : (∑ p ∈ codes n, ((fiber n (runset n p)).card : ℤ)) =
        ∑ p ∈ codes n, avoid p.2.1 (p.2.1-1) := by
      apply sum_congr rfl
      intro p hp
      rw [fiber_size n _ (small hp),number hp]
    rw [e]
    simp only [codes,sum_sigma,pair_sum,Formula.a,Formula.pre,Formula.f]
  · intro p hp q hq ne
    apply disjoint_left.mpr
    intro l u v
    exact ne (one_code hp hq (recover (small hp) (small hq) u v))

end
end Runs
