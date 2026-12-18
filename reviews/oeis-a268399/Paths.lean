import Mathlib.Data.Set.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.SplitIfs
namespace Below
noncomputable section

/-- True moves east. Height h is x−y before this step. The interior of
an east step lies below y=x−1 exactly when h is at least one. -/
def marks (h : ℤ) : List Bool → ℕ
  | [] => 0
  | true :: w => (if 0 < h then 1 else 0) + marks (h+1) w
  | false :: w => marks (h-1) w

def paths (e b k : ℕ) : Set (List Bool) :=
  {w | w.count true = e ∧ w.count false = b ∧ marks ((b:ℤ)-e) w = k}

def A (e b k : ℕ) : ℕ := (paths e b k).ncard

theorem finite (e b k : ℕ) : (paths e b k).Finite := by
  have len (w : List Bool) : w.length = w.count true + w.count false := by
    induction w with
    | nil => simp
    | cons x w ih => cases x <;> simp [ih] <;> omega
  have allWords (n : ℕ) : {w : List Bool | w.length = n}.Finite := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ((ih.image (List.cons true)).union (ih.image (List.cons false))).subset
      intro w h
      cases w with
      | nil => simp at h
      | cons x w =>
        cases x
        · exact Or.inr ⟨w,by simpa using h,rfl⟩
        · exact Or.inl ⟨w,by simpa using h,rfl⟩
  apply (allWords (e+b)).subset
  rintro w ⟨t,f,_⟩
  exact (len w).trans (by rw [t,f])
end
end Below
