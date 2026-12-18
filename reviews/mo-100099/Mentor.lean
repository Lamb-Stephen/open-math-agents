import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
open Finset
namespace Mentor

/-- b j is the optional second increase in the pair of years 2j+1 and 2j+2. -/
def extra (b : ℕ → Bool) (t : ℕ) := ∑ j ∈ range t, (b j).toNat
def depth (b : ℕ → Bool) (t : ℕ) := (t+1)/2 + extra b (t/2)
def parent (b : ℕ → Bool) (t : ℕ) :=
  if t % 2 = 1 ∨ b (t/2-1) then t-1 else t-2

lemma bounds (b : ℕ → Bool) (t : ℕ) : t ≤ 2 * depth b t ∧ depth b t ≤ t := by
  have h : extra b (t/2) ≤ t/2 := by
    unfold extra
    calc
      _ ≤ ∑ _j ∈ range (t/2), (1:ℕ) := sum_le_sum fun j _ => by cases b j <;> decide
      _ = _ := by simp <;> rfl
  unfold depth
  omega

lemma zero (b : ℕ → Bool) : depth b 0 = 0 := by simp [depth,extra]

lemma lag (b : ℕ → Bool) (t : ℕ) (ht : 0 < t) :
    parent b t < t ∧ t ≤ parent b t + 2 := by
  unfold parent
  split <;> omega

lemma step (b : ℕ → Bool) (t : ℕ) (ht : 0 < t) :
    depth b t = depth b (parent b t) + 1 := by
  by_cases e : t % 2 = 1
  · rw [parent,if_pos (Or.inl e)]
    unfold depth
    rw [show (t-1)/2 = t/2 by omega]
    omega
  have h : extra b (t/2) = extra b (t/2-1) + (b (t/2-1)).toNat := by
    unfold extra
    rw [← sum_range_succ,show t/2-1+1 = t/2 by omega]
  unfold parent depth
  by_cases a : b (t/2-1) = true
  · rw [if_pos (Or.inr a),show (t-1)/2 = t/2-1 by omega]
    rw [a] at h
    simp only [Bool.toNat_true] at h
    omega
  rw [if_neg (by simp [e,a]),show (t-2)/2 = t/2-1 by omega]
  simp [a] at h
  omega

def link (b : ℕ → Bool) (T x y : ℕ) :=
  (0 < x ∧ x ≤ T ∧ parent b x = y) ∨ (0 < y ∧ y ≤ T ∧ parent b y = x)

inductive Path (b : ℕ → Bool) (T : ℕ) : ℕ → ℕ → Prop
  | root : Path b T 0 0
  | extend {x y d} : Path b T x d → link b T x y → Path b T y (d+1)

theorem distance (b : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    IsLeast {d | Path b T t d} (depth b t) := by
  constructor
  · change Path b T t (depth b t)
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases e : t = 0
      · subst t; rw [zero];exact .root
      have p := Nat.pos_of_ne_zero e
      have l := (lag b t p).1
      rw [step b t p]
      exact .extend (ih _ l (l.le.trans ht)) (Or.inr ⟨p,ht,rfl⟩)
  intro d h
  change Path b T t d at h
  clear ht
  induction h with
  | root => rw [zero]
  | @extend x y d _ e ih =>
    rcases e with ⟨p,_,rfl⟩|⟨p,_,rfl⟩
    · have := step b x p
      omega
    · rw [step b y p];omega
end Mentor
