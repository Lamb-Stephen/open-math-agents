import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Simsun
-- Extend by the empty permutation to make p=0 meaningful.
def c : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
      if (n + 1) / 2 < k + 1 then 0
      else (k + 2) * c n (k + 1) + (n + 1 - 2 * (k + 1) + 1) * c n k

lemma cz (n : ℕ) : c n 0 = 1 := by cases n <;> simp [c]
lemma top (n k : ℕ) : c n k ≤ 2^n * (k+1)^n := by
  induction n generalizing k with
  | zero => simp [c]; split <;> decide
  | succ n ih =>
    cases k with
    | zero => rw [cz]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    | succ k =>
      rw [c]
      split
      · omega
      have a : n*(k+1)^n ≤ (k+2)^(n+1) := by
        clear ih
        rename_i bound
        clear bound
        induction n with
        | zero => simp
        | succ n ih =>
          have u := Nat.mul_le_mul_right (k+1) ih
          have v := Nat.pow_le_pow_left (show k+1 ≤ k+2 by omega) (n+1)
          rw [pow_succ (k+2) (n+1)]
          rw [pow_succ (k+1)] at v ⊢
          nlinarith only [u,v,Nat.zero_le ((k+2)^(n+1))]
      have b := Nat.mul_le_mul_left (k+2) (ih (k+1))
      have d := Nat.mul_le_mul (show n+1-2*(k+1)+1≤n by omega) (ih k)
      apply (Nat.add_le_add b d).trans
      have g := Nat.mul_le_mul_left (2^n) a
      rw [pow_succ] at g
      rw [pow_succ,pow_succ]
      change (k+2)*(2^n*(k+2)^n) + _ ≤ 2^n*2*((k+2)^n*(k+2))
      linarith only [g]

lemma jumps (t i : ℕ) (h : i≤t) : t^i ≤ c (2*t+i) i := by
  induction i with
  | zero => simp [cz]
  | succ i ih =>
    rw [← Nat.add_assoc,c,if_neg (by omega),pow_succ']
    exact (Nat.mul_le_mul (by omega : t≤2*t+i+1-2*(i+1)+1)
      (ih (by omega))).trans (Nat.le_add_left _ _)

lemma stay (k i : ℕ) : k^(k+i) ≤ c (2*k+k+i) k := by
  induction i with
  | zero => simpa using jumps k k le_rfl
  | succ i ih =>
    cases k with
    | zero => simp [cz]
    | succ k =>
      rw [← Nat.add_assoc,← Nat.add_assoc,c,if_neg (by omega),pow_succ']
      exact (Nat.mul_le_mul (by omega : k+1≤k+2) ih).trans (Nat.le_add_right _ _)

lemma bottom (p k : ℕ) (h : 3*k ≤ 2*p) : k^(2*p-2*k) ≤ c (2*p) k := by
  have s := stay k (2*p-3*k)
  rwa [show k+(2*p-3*k)=2*p-2*k by omega,show 2*k+k+(2*p-3*k)=2*p by omega] at s
end Simsun
