import Glue
import Mathlib.Data.Finset.Max

namespace Runs
open Finset
noncomputable section
open scoped Classical

def forced (s b : Pool) : Finset Word := (perms s).filter (fun l => ∀ i ∈ b, bond i l)

def fits (s b : Pool) := ∀ i ∈ b, i ∈ s ∧ i+1 ∈ s

theorem lift_perm {s : Pool} {l : Word} {t : ℕ} (ha : t ∈ s) (hb : t+1 ∈ s)
    (hl : l ∈ perms (s.erase (t+1))) : expand t l ∈ perms s := by
  obtain ⟨nd,mem⟩ := (in_perms _ _).mp hl
  have h := expanded ((mem t).mpr (mem_erase.mpr ⟨by omega,ha⟩) : t ∈ l)
  apply (in_perms _ _).mpr
  refine ⟨h.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [mem],nd⟩),?_⟩
  intro i
  rw [h.mem_iff,List.mem_cons,mem,mem_erase]
  by_cases e : i = t+1
  · subst i; simp [hb]
  · simp [e]

theorem drop_perm {s : Pool} {l : Word} (t : ℕ) (hl : l ∈ perms s) :
    l.erase (t+1) ∈ perms (s.erase (t+1)) := by
  obtain ⟨nd,mem⟩ := (in_perms _ _).mp hl
  apply (in_perms _ _).mpr
  refine ⟨nd.erase _,?_⟩
  intro i
  rw [mem_erase]
  by_cases e : i = t+1
  · subst i; simp [nd.not_mem_erase]
  · simp [List.mem_erase_of_ne e,mem,e]

theorem glue {s b : Pool} {t : ℕ} (ha : t ∈ s) (hb : t+1 ∈ s)
    (lt : ∀ i ∈ b, i < t) :
    forced s (insert t b) = (forced (s.erase (t+1)) b).image (expand t) := by
  ext l
  simp only [forced,mem_filter,mem_image,forall_mem_insert]
  constructor
  · rintro ⟨hl,z,u⟩
    have eq := restore ((in_perms _ _).mp hl).1 z
    refine ⟨l.erase (t+1),⟨drop_perm t hl,?_⟩,eq⟩
    intro i hi
    rw [← lower (lt i hi),eq]
    exact u i hi
  · rintro ⟨x,⟨hx,u⟩,rfl⟩
    refine ⟨lift_perm ha hb hx,added ?_,fun i hi => (lower (lt i hi) _).mpr (u i hi)⟩
    exact ((in_perms _ _).mp hx).2 t |>.mpr (mem_erase.mpr ⟨by omega,ha⟩)

theorem forced_size (b s : Pool) (h : fits s b) :
    (forced s b).card = (s.card-b.card).factorial := by
  induction b using Finset.induction_on_max generalizing s with
  | empty => simp [forced,size]
  | @insert t b lt ih =>
    obtain ⟨ha,hb⟩ := h t (mem_insert_self _ _)
    have ht : t ∉ b := fun z => (lt t z).false
    have sub : fits (s.erase (t+1)) b := by
      intro i hi
      obtain ⟨u,v⟩ := h i (mem_insert_of_mem hi)
      have := lt i hi
      exact ⟨mem_erase.mpr ⟨by omega,u⟩,mem_erase.mpr ⟨by omega,v⟩⟩
    rw [glue ha hb lt,card_image_of_injOn,ih _ sub,card_erase_of_mem hb,
        card_insert_of_notMem ht,show s.card-1-b.card = s.card-(b.card+1) by omega]
    intro x hx y hy e
    have u (z : Word) (hz : z ∈ forced (s.erase (t+1)) b) : t+1 ∉ z := by
      rw [((in_perms _ _).mp (mem_filter.mp hz).1).2]; simp
    rw [← cancel (u x hx),← cancel (u y hy),e]

end
end Runs
