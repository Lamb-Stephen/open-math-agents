import Translate
import Totals
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

open Kind
noncomputable section
open scoped Classical

def keep (p : Finset (Fin n) → Prop) := univ.filter p

def full (U : Finset (Fin n)) := Indep U ∧ U.card = n/2
def larger (U : Finset (Fin n)) := ∃ V : Finset (Fin n), Indep V ∧ U.card < V.card
def minus (U : Finset (Fin n)) := Indep U ∧ larger U ∧ U.Nonempty
def plus (U : Finset (Fin n)) := Indep U ∧ larger U ∧ Stable U

def count (p : ∀ {m : ℕ} [NeZero m], Finset (Fin m) → Prop) (m : ℕ) : ℤ :=
  if h : 3 ≤ m then
    letI : NeZero m := ⟨by omega⟩
    (keep (n:=m) p).card
  else 0

theorem asSets (hn : 4 ≤ n) (k : Kind) (p : Finset (Fin n) → Prop)
    (e : ∀ x, accepts k x ↔ p (vertices x)) :
    (keep p).card = total k n := by
  rw [enumerated k n hn]
  symm
  apply card_bij' (fun x _ => words n x) (fun U _ => (words n).symm U)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(e x).mp (mem_filter.mp hx).2⟩
  · intro U hu
    refine mem_filter.mpr ⟨mem_univ _,(e _).mpr ?_⟩
    change p (words n ((words n).symm U))
    rw [Equiv.apply_symm_apply]
    exact (mem_filter.mp hu).2
  · exact fun _ _ => Equiv.symm_apply_apply _ _
  · exact fun _ _ => Equiv.apply_symm_apply _ _

theorem upper {U : Finset (Fin n)} (h : Indep U) : U.card ≤ n/2 := by
  obtain ⟨x,rfl⟩ := (words n).surjective U
  change Indep (vertices x) at h
  change (vertices x).card ≤ _
  have := weight x h
  omega

theorem count_full (hn : 4 ≤ n) : (keep (n:=n) full).card = total tight n := by
  apply asSets hn
  intro x
  unfold accepts full
  rw [basic tight (by decide)]
  exact and_congr_right fun h => by have := weight x h; omega

theorem strict_iff (hn : 4 ≤ n) {U : Finset (Fin n)} (h : Indep U) :
    larger U ↔ ¬ full U := by
  constructor
  · rintro ⟨V,hv,lt⟩ ⟨_,e⟩
    have := upper hv
    omega
  · intro g
    have pos : 0 < (keep (n:=n) full).card := by
      rw [count_full hn,tight_total n hn]
      split <;> omega
    obtain ⟨V,hv⟩ := card_pos.mp pos
    obtain ⟨a,b⟩ := (mem_filter.mp hv).2
    have := upper h
    have ne : U.card ≠ n/2 := fun e => g ⟨h,e⟩
    exact ⟨V,a,by omega⟩

theorem full_stable {U : Finset (Fin n)} (h : full U) : Stable U := by
  intro V hv gt
  have := upper hv
  have := h.2
  omega

end
end Cycle
