import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
namespace CoreTriples

structure T where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq, Repr

def Valid (t : T) := 0 < t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.a^2+t.b^2=t.c^2
def Has (t : T) (x : ℕ) := x=t.a ∨ x=t.b ∨ x=t.c
instance (t : T) : Decidable (Valid t) := by unfold Valid;infer_instance
instance (t : T) (x : ℕ) : Decidable (Has t x) := by unfold Has;infer_instance

def Live : ℕ → T → Prop
| 0,t => Valid t
| d+1,t => Live d t ∧ ∀ x, Has t x → ∃ u, u ≠ t ∧ Has u x ∧ Live d u

def Stable (t : T) := ∀ d, Live d t
def Survives (x : ℕ) := ∃ t, Stable t ∧ Has t x
def Link (x y : ℕ) := ∃ t, Stable t ∧ Has t x ∧ Has t y

lemma sound {d t} (h : Live d t) : Valid t := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih h.1

lemma bounds {x t} (h : Valid t) (a : Has t x) : 0 < x ∧ t.a ≤ x ∧ x ≤ t.c := by
  unfold Valid at h
  unfold Has at a
  omega

lemma cap {t} (h : Valid t) : t.c ≤ t.a^2 := by
  obtain ⟨_,_,g,e⟩ := h
  have b : 1+t.b ≤ t.c := by omega
  nlinarith [Nat.mul_le_mul_right t.c b,Nat.mul_le_mul_left t.b g.le]

def scale (x : ℕ) (t : T) : T := ⟨x*t.a,x*t.b,x*t.c⟩

lemma scaled {x t} (p : 0<x) (h : Valid t) : Valid (scale x t) := by
  refine ⟨Nat.mul_pos p h.1,Nat.mul_lt_mul_of_pos_left h.2.1 p,
    Nat.mul_lt_mul_of_pos_left h.2.2.1 p,?_⟩
  simp only [scale,mul_pow,← mul_add,h.2.2.2]

lemma member {x t z} (h : Has t z) : Has (scale x t) (x*z) := by
  rcases h with h|h|h <;> simp [Has,h,scale]
lemma flip {x t z} (h : Has t z) : Has (scale x t) (z*x) := by
  rw [mul_comm];exact member h
end CoreTriples
