import Equality
import Extra
import Finite
namespace Narrow
open Finset Polynomial
noncomputable section

lemma exists_fit (n count : ℕ) : possible n count ((count-1)^n) := by
  refine ⟨X^n,natDegree_X_pow _,(range count).image (fun i : ℕ => (i:ℤ)),?_,?_⟩
  · rw [card_image_of_injective _ Nat.cast_injective,card_range]
  · intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    rw [eval_pow,eval_X]
    have u : m ≤ count-1 := by have := mem_range.mp hm;omega
    exact ⟨by positivity,by exact_mod_cast Nat.pow_le_pow_left u n⟩

def widths (n count : ℕ) : Finset ℕ := by
  classical
  exact (range ((count-1)^n+1)).filter (feasible n count)

lemma existsWidth {n count : ℕ} (hn : 0<n) (hc : n<count) : (widths n count).Nonempty := by
  classical
  exact ⟨(count-1)^n,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),
    (finiteTest hn hc).mpr (exists_fit n count)⟩⟩

def minimum (n count : ℕ) (hn : 0<n) (hc : n<count) :=
  (widths n count).min' (existsWidth hn hc)

theorem main (n count : ℕ) (hn : 0<n) (hc : n<count) :
    IsLeast {d | possible n count d} (minimum n count hn hc) := by
  classical
  have a := (widths n count).min'_mem (existsWidth hn hc)
  change minimum n count hn hc ∈ widths n count at a
  obtain ⟨l,g⟩ := mem_filter.mp a
  refine ⟨(finiteTest hn hc).mp g,?_⟩
  intro d hd
  by_cases b : d ≤ (count-1)^n
  · apply min'_le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(finiteTest hn hc).mpr hd⟩
  · have := mem_range.mp l
    omega

theorem both (n : ℕ) (hn : 1<n) :
    IsLeast {d | fits n d} (minimum n (n+1) (by omega) (by omega)) ∧
    IsLeast {d | possible n (n+2) d} (minimum n (n+2) (by omega) (by omega)) :=
  ⟨main _ _ _ _,main _ _ _ _⟩
end
end Narrow
#print axioms Narrow.both
#print axioms Narrow.lower
#print axioms Narrow.exactWidth
#print axioms Narrow.finiteTest
#print axioms Narrow.equality
#print axioms Narrow.countBound
