import Algorithm
namespace CoreTriples
open Finset

def fast (K : ℕ) : ℕ → Finset T → Finset T
| 0,S => S
| d+1,S =>
  let S' := step K S
  if S'.card = S.card then S else fast K d S'

lemma fast_eq (K d n : ℕ) : fast K d (stage K n) = stage K (n+d) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [fast]
    split
    · next h =>
      have e : stage K (n+1) = stage K n := eq_of_subset_of_card_le (sub _ _) h.ge
      have g (m : ℕ) : stage K (n+m) = stage K n := by
        induction m with
        | zero => rfl
        | succ m hm =>
          rw [← Nat.add_assoc,stage,hm]
          exact e
      exact (g _).symm
    · change fast K d (stage K (n+1)) = _
      rw [ih,show n+1+d=n+(d+1) by omega]

def sieve (K : ℕ) := fast K (pool K).card (pool K)
lemma sieve_eq (K : ℕ) : sieve K = core K := by
  have h := fast_eq K (pool K).card 0
  rw [Nat.zero_add] at h
  exact h

def decideStable (x : ℕ) : Bool := decide (∃ t ∈ sieve (max 12 x), Has t x)
theorem correct (x : ℕ) : decideStable x = true ↔ Survives x := by
  simp only [decideStable,sieve_eq]
  exact algorithm x
end CoreTriples
