import Assemble
import Convolution

namespace Plane
open Finset

def Good (F : Builder) (n : ℕ) :=
  Correct F n ∧ ∀ s : Labels, s.card ≤ n → (F s).card = count s.card

variable {F : Builder} {s : Labels} {n r : ℕ}

theorem per_root (hf : Good F n) (hs : s.card = n+1) (hr : r ∈ s) :
    (rooted F s r).card =
      if least s r then conv count count n else 2 * count n := by
  have h := card_erase_of_mem hr
  rw [hs,Nat.add_sub_cancel] at h
  rw [root_card hf.1 hs hr]
  have t : (∑ l ∈ choices s r, (F l).card * (F (s.erase r \ l)).card) =
      ∑ l ∈ choices s r, count l.card * count (n-l.card) := by
    apply sum_congr rfl
    intro l hl
    obtain ⟨a,b⟩ := smaller hs hr hl
    rw [hf.2 _ a,hf.2 _ b,card_sdiff_of_subset ((choice _ _ _).mp hl).1,h]
  rw [t,choices]
  split
  · have v := sum_powerset_apply_card (x := s.erase r) (fun j => count j * count (n-j))
    rw [h] at v
    simpa only [nsmul_eq_mul,Nat.cast_id,conv] using v
  · next e =>
    have ne : (∅ : Labels) ≠ s.erase r := by
      intro eq
      apply e
      intro i hi
      by_cases v : i = r
      · omega
      have t : i ∈ s.erase r := mem_erase.mpr ⟨v,hi⟩
      rw [← eq] at t
      exact False.elim (notMem_empty _ t)
    rw [sum_insert (by simpa using ne),sum_singleton,h,card_empty,Nat.sub_self,Nat.sub_zero,
      zero,one_mul,mul_one,two_mul]

theorem tally (hf : Good F n) (hs : s.card = n+1) :
    (combine F s).card = count s.card := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  let r := s.min' hn
  have hr : r ∈ s := min'_mem _ _
  have le : least s r := fun i hi => min'_le _ _ hi
  rw [combine_card,← add_sum_erase _ _ hr,per_root hf hs hr,if_pos le]
  have h : (∑ i ∈ s.erase r, (rooted F s i).card) = ∑ _i ∈ s.erase r, 2 * count n := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ne,u⟩ := mem_erase.mp hi
    exact (per_root hf hs u).trans (if_neg (fun v => ne (le_antisymm (v r hr) (le i u))))
  rw [h,sum_const,card_erase_of_mem hr,hs,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_id,recursion]
  ring

theorem finite_builder (n : ℕ) : ∃ F, Good F n := by
  induction n with
  | zero =>
    refine ⟨fun _ => {Tree.nil},?_,?_⟩
    · intro s hs t
      have e : s = ∅ := card_eq_zero.mp (by omega)
      rw [e]
      cases t <;> simp [family,valid,names]
    · intro s hs
      rw [show s.card = 0 by omega,zero,card_singleton]
  | succ n ih =>
    obtain ⟨F,hf⟩ := ih
    refine ⟨fun s => if s.card ≤ n then F s else combine F s,?_,?_⟩
    · intro s hs t
      dsimp only
      split
      · next h => exact hf.1 s h t
      · exact combined hf.1 (by omega) t
    · intro s hs
      dsimp only
      split
      · next h => exact hf.2 _ h
      · exact tally hf (by omega)

theorem size (s : Labels) : (family s).Finite ∧ (family s).ncard = count s.card := by
  obtain ⟨F,hf⟩ := finite_builder s.card
  have e : family s = ↑(F s) := Set.ext (fun t => (hf.1 _ le_rfl t).symm)
  rw [e,Set.ncard_coe_finset]
  exact ⟨finite_toSet _,hf.2 _ le_rfl⟩

end Plane
