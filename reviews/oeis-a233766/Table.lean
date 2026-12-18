import Block
namespace Croft
noncomputable section

def digitLucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => digits (digitLucas n + digitLucas (n+1))

theorem same (n : ℕ) : digitLucas n = root (lucas n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · decide
    · decide
    rw [digitLucas.eq_3,ih n (by omega),ih (n+1) (by omega),lucas.eq_3]
    exact add _ _ (positive n).1 (positive n).2

def printed (n : ℕ) := block (n%24)

theorem before (n : ℕ) (h : n < 24) : term n = printed n := by
  rw [printed,Nat.mod_eq_of_lt h,first n (by omega)]

theorem divergence : term 24 = 9 ∧ printed 24 = 2 ∧ term 0 = 2 := by
  rw [first 24 (by decide),first 0 (by decide)]
  decide

theorem mismatch :
    ((List.range 96).filter (fun i => block (i%32) != printed i)).length = 66 := by
  decide
end
end Croft
