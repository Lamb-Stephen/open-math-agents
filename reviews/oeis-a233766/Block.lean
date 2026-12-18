import Index
import Lucas
namespace Croft
noncomputable section

/-- Position n+1, using the first Lucas number L(0) at selected index 1. -/
def term (n : ℕ) := root (lucas (Nat.nth good n - 1))
def block (i : ℕ) := [2,9,6,7,2,9,3,7,9,7,2,9,3,2,7,6,7,9,3,2,7,9,6,2,9,2,7,9,6,7,2,3].getD i 0

theorem evalTerm (n : ℕ) : term n = (state (pos n-1)).1 := by
  rw [term,indexed,link]

theorem period (n : ℕ) : term (n+32) = term n := by
  rw [evalTerm,evalTerm,shift,show pos n + 120 - 1 = pos n - 1 + 120 by
    have := pos_pos n
    omega,cycle120]

theorem reduce (m : ℕ) : state m = state (m%24) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 24
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨k,rfl⟩ : ∃ k, m = k+24 := ⟨m-24,by omega⟩
    rw [cycle24,ih k (by omega),show (k+24)%24 = k%24 by omega]

set_option maxHeartbeats 1000000 in
theorem first (i : ℕ) (h : i < 32) : term i = block i := by
  rw [evalTerm,reduce]
  interval_cases i <;> decide

theorem all_terms (n : ℕ) : term n = block (n%32) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 32
    · rw [Nat.mod_eq_of_lt h,first n h]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+32 := ⟨n-32,by omega⟩
    rw [period,ih k (by omega),show (k+32)%32 = k%32 by omega]

theorem least (p : ℕ) (hp : 0 < p) (h : ∀ n, term (n+p) = term n) : 32 ≤ p := by
  by_contra! l
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [all_terms] at a b c
  interval_cases p <;> first | exact absurd a (by decide) | exact absurd b (by decide) |
    exact absurd c (by decide)
end
end Croft
