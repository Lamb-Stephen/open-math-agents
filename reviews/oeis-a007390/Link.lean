import Count
namespace Cycle
open Kind Finset
noncomputable section
open scoped Classical

def a : ℕ → ℤ := count (@minus)
def b : ℕ → ℤ := count (@plus)

theorem tiny : a 3 = 0 ∧ b 3 = 0 := by
  have h : keep (n:=3) minus = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨_,⟨V,hv,gt⟩,q⟩ := (mem_filter.mp hu).2
    have := upper hv
    have := card_pos.mpr q
    omega
  have g : keep (n:=3) plus = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨_,⟨V,hv,gt⟩,q⟩ := (mem_filter.mp hu).2
    have := upper hv
    have w := q V hv gt
    have := card_le_card (show U \ V ⊆ U from sdiff_subset)
    have := card_le_card (show V \ U ⊆ V from sdiff_subset)
    unfold dist at w
    omega
  simp [a,b,count,h,g]

theorem first : a = Lucas.a := by
  funext n
  by_cases small : n ≤ 3
  · interval_cases n
    · decide
    · decide
    · decide
    · rw [tiny.1]; decide
  have hn : 4 ≤ n := by omega
  letI : NeZero n := ⟨by omega⟩
  have z := plain_total n hn
  rw [minus_count hn,tight_total n hn] at z
  unfold a count Lucas.a Lucas.b
  rw [dif_pos (by omega)]
  split_ifs at * <;> omega

theorem second : b = Third.a := by
  funext n
  by_cases small : n ≤ 3
  · interval_cases n
    · decide
    · decide
    · decide
    · rw [tiny.2]; decide
  have hn : 4 ≤ n := by omega
  letI : NeZero n := ⟨by omega⟩
  have z := third_total n hn
  rw [plus_count hn,tight_total n hn] at z
  unfold b count Third.a Third.b
  rw [dif_pos (by omega)]
  split_ifs at * <;> omega
end
end Cycle
