import Sites
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Pack
open Finset
variable {ι E : Type} [DecidableEq ι] {N : ℕ}

def valid (S : Finset ι) (f : E → Site ι) (w : ι → ℕ) (N : ℕ) :=
  (∑ i ∈ S, w i) < N ∧ ∀ a, (f a).1 ∈ S ∧ (f a).2 ≤ w (f a).1

variable {S : Finset ι} {f : E → Site ι} {w : ι → ℕ}

lemma small (h : valid S f w N) (a : E) : (f a).2 < N :=
  lt_of_le_of_lt ((h.2 a).2.trans
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (h.2 a).1)) h.1

lemma distinct_test (h : valid S f w N) {a b : E} (e : (f a).1 = (f b).1)
    (x : ι → ZMod N) :
    value x (f a) = value x (f b) ↔ (f a).2 = (f b).2 := by
  unfold value
  rw [e,add_right_inj]
  constructor
  · intro eq
    have he := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt (small h a), ZMod.val_natCast_of_lt (small h b)] at he
  exact fun eq => by rw [eq]

lemma shrink (h : valid S f w N) {a b : E} (ne : (f a).1 ≠ (f b).1) :
    ∃ v, valid (S.erase (f b).1) (joinSite (f a) (f b) ∘ f) v N := by
  let i := (f a).1
  let j := (f b).1
  have hi : i ∈ S.erase j := mem_erase.mpr ⟨ne,(h.2 a).1⟩
  have hj : j ∈ S := (h.2 b).1
  let v := fun l => w l + if l = i then w j else 0
  refine ⟨v,?_,?_⟩
  · change ∑ l ∈ S.erase j, v l < N
    unfold v
    rw [sum_add_distrib, sum_ite_eq',if_pos hi,sum_erase_add _ _ hj]
    exact h.1
  intro c
  obtain ⟨hc,bc⟩ := h.2 c
  have ba := (h.2 a).2
  have bb := (h.2 b).2
  simp only [Function.comp_apply,joinSite]
  split_ifs with hi' hj'
  · refine ⟨hi,?_⟩
    rw [hi'] at bc
    simpa [v,i,j] using Nat.add_le_add bc bb
  · refine ⟨hi,?_⟩
    rw [hj'] at bc
    simpa [v,i,j, Nat.add_comm] using Nat.add_le_add bc ba
  · exact ⟨mem_erase.mpr ⟨hj',hc⟩,bc.trans (Nat.le_add_right _ _)⟩
end Pack
