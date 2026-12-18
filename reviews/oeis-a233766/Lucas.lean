import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.IntervalCases
namespace Croft

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k+2 => lucas k + lucas (k+1)

def root (n : ℕ) := (n-1)%9+1
def digits (n : ℕ) := (Nat.digits 10 n).sum

theorem small (n : ℕ) (h : 1 ≤ n) (k : n ≤ 18) : digits n = root n := by
  interval_cases n <;> decide

theorem add (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    digits (root a + root b) = root (a+b) := by
  rw [small] <;> unfold root <;> omega

def state : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | n+1 =>
    let p := state n
    (p.2,digits (p.1+p.2))

theorem positive (n : ℕ) : 0 < lucas n ∧ 0 < lucas (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [lucas.eq_3];omega

theorem link (n : ℕ) : state n = (root (lucas n),root (lucas (n+1))) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [state,ih,lucas.eq_3]
    exact congrArg (Prod.mk _) (add _ _ (positive n).1 (positive n).2)

theorem cycle24 (n : ℕ) : state (n+24) = state n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+24 = (n+24)+1 by omega,state.eq_2,ih,state.eq_2 n]

theorem cycle120 (n : ℕ) : state (n+120) = state n := by
  rw [cycle24 (n+96),cycle24 (n+72),cycle24 (n+48),cycle24 (n+24),cycle24 n]
end Croft
