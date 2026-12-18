import Allow
import Mathlib.Tactic.Tauto
namespace Molien
open Finset

def r (x : E) : E := (x.2.1,x.1,x.2.2.2,x.2.2.1)
def s (x : E) : E := (x.2.2.1,x.2.2.2,x.1,x.2.1)
def t (x : E) : E := (x.2.2.2,x.2.2.1,x.2.1,x.1)
def orbit (x : E) : Finset E := {x,r x,s x,t x}
def pick (x : E) : Prop := x.2.1%4=x.2.2.1%4 ∧ x.2.1%4=x.2.2.2%4
instance (x) : Decidable (pick x) := by unfold pick;infer_instance
def reps (n : ℕ) := (permitted n).filter pick

lemma refl (x : E) : x ∈ orbit x := by simp [orbit]
lemma flip {x y} (h : y ∈ orbit x) : x ∈ orbit y := by
  simp only [orbit,mem_insert,mem_singleton] at *
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

lemma orbit_eq {x y} (h : y ∈ orbit x) : orbit y = orbit x := by
  ext z
  simp only [orbit,mem_insert,mem_singleton] at *
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · change (z=r x ∨ z=x ∨ z=t x ∨ z=s x) ↔ _
    tauto
  · change (z=s x ∨ z=t x ∨ z=x ∨ z=r x) ↔ _
    tauto
  · change (z=t x ∨ z=s x ∨ z=r x ∨ z=x) ↔ _
    tauto

lemma perm {n x y} (a : x ∈ permitted n) (b : y ∈ orbit x) : y ∈ permitted n := by
  simp only [orbit,mem_insert,mem_singleton] at b
  rw [perm_mem] at a ⊢
  rcases b with rfl|rfl|rfl|rfl <;> simp only [r,s,t,total,same] at * <;> omega

lemma exists_pick {n x} (hn : n%2=1) (h : x ∈ permitted n) :
    ∃ y ∈ reps n, x ∈ orbit y := by
  have e : pick x ∨ pick (r x) ∨ pick (s x) ∨ pick (t x) := by
    rw [perm_mem] at h
    simp only [pick,r,s,t,total,same] at *
    have test : ∀ a b c d : Fin 4,
        ((a:ℕ)+((b:ℕ)+((c:ℕ)+d)))%4=2 →
        (a:ℕ)%2=(b:ℕ)%2 ∧ (a:ℕ)%2=(c:ℕ)%2 ∧ (a:ℕ)%2=(d:ℕ)%2 →
        ((b:ℕ)=c ∧ (b:ℕ)=d) ∨ ((a:ℕ)=d ∧ (a:ℕ)=c) ∨ ((d:ℕ)=a ∧ (d:ℕ)=b) ∨
        ((c:ℕ)=b ∧ (c:ℕ)=a) := by decide
    apply test ⟨x.1%4,by omega⟩ ⟨x.2.1%4,by omega⟩ ⟨x.2.2.1%4,by omega⟩ ⟨x.2.2.2%4,by omega⟩
    · dsimp
      rw [← Nat.add_mod_mod, ← Nat.mod_add_mod, ← Nat.mod_add_mod]
      omega
    · simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      exact h.2
  have a (y) (hy : y ∈ orbit x) (p : pick y) :
      ∃ z ∈ reps n, x ∈ orbit z := ⟨y,mem_filter.mpr ⟨perm h hy,p⟩,flip hy⟩
  rcases e with e|e|e|e <;> exact a _ (by simp [orbit]) e

lemma diff {n x} (hn : n%2=1) (h : x ∈ reps n) :
    x.1%4 ≠ x.2.1%4 ∧ x.1%4 ≠ x.2.2.1%4 ∧ x.1%4 ≠ x.2.2.2%4 := by
  simp only [reps,mem_filter,perm_mem,total,same,pick] at h
  omega
end Molien
