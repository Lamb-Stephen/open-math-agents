import Pool
namespace CoreTriples
open Finset

def OK (K : ℕ) (S : Finset T) (t : T) (x : ℕ) :=
  x ≤ K → ∃ u ∈ S, u ≠ t ∧ Has u x

instance (K S t x) : Decidable (OK K S t x) := by
  unfold OK
  infer_instance

def step (K : ℕ) (S : Finset T) :=
  S.filter (fun t => OK K S t t.a ∧ OK K S t t.b ∧ OK K S t t.c)

lemma step_iff {K S t} : t ∈ step K S ↔ t ∈ S ∧ ∀ x, Has t x → OK K S t x := by
  rw [step,mem_filter]
  constructor
  · rintro ⟨h,a,b,c⟩
    refine ⟨h,?_⟩
    rintro x (rfl|rfl|rfl)
    · exact a
    · exact b
    · exact c
  · rintro ⟨h,g⟩
    exact ⟨h,g _ (.inl rfl),g _ (.inr (.inl rfl)),g _ (.inr (.inr rfl))⟩

def stage (K : ℕ) : ℕ → Finset T
| 0 => pool K
| d+1 => step K (stage K d)

lemma sub (K d) : stage K (d+1) ⊆ stage K d := fun _ ht => (step_iff.mp ht).1

lemma initial (K d) : stage K d ⊆ pool K := by
  induction d with
  | zero => exact Subset.rfl
  | succ d ih => exact Subset.trans (sub K d) ih

lemma ends (K d) : stage K (d+1) = stage K d ∨ (stage K (d+1)).card + d < (pool K).card := by
  induction d with
  | zero =>
    by_cases h : stage K (0+1) = stage K 0
    · exact .inl h
    · have z := card_lt_card (show stage K 1 ⊂ stage K 0 from
        ⟨sub K 0, fun e => h (Subset.antisymm (sub K 0) e)⟩)
      exact .inr z
  | succ d ih =>
    rcases ih with g|g
    · left;rw [stage,g];exact g
    by_cases h : stage K (d+1+1) = stage K (d+1)
    · exact .inl h
    · have z := card_lt_card (show stage K (d+1+1) ⊂ stage K (d+1) from
        ⟨sub K _, fun e => h (Subset.antisymm (sub K _) e)⟩)
      right;omega

def core (K : ℕ) := stage K (pool K).card

lemma fixed (K : ℕ) : step K (core K) = core K :=
  (ends K (pool K).card).resolve_right (by omega)
end CoreTriples
