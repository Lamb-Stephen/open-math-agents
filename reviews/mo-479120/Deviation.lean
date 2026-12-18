import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
namespace Row

def a (h x : ℕ) : ℕ → ℕ
| 0 => x
| t+1 => a h x t + (a h x t).gcd (h+t+1)

variable {h x : ℕ}
def d (h x t : ℕ) := a h x t - (h+t+1)
lemma rep (hx : h < x) (t : ℕ) : a h x t = h+t+1+d h x t := by
  have m : h+t < a h x t := by
    induction t with
    | zero => simpa [a] using hx
    | succ t ih =>
      have : 0 < (a h x t).gcd (h+t+1) := Nat.gcd_pos_of_pos_right _ (by omega)
      rw [a];omega
  unfold d
  omega

lemma step (hx : h < x) (t : ℕ) :
    d h x (t+1)+1 = d h x t + (d h x t).gcd (h+t+1) := by
  have u := rep hx (t+1)
  rw [a,rep hx t,Nat.add_comm (h+t+1) (d h x t),Nat.gcd_add_self_left] at u
  omega

lemma inc (hx : h < x) (t : ℕ) : d h x t ≤ d h x (t+1) := by
  have := step hx t
  have := Nat.gcd_pos_of_pos_right (d h x t) (show 0 < h+t+1 by omega)
  omega

lemma parity (hx : h < x) (t : ℕ) (he : Even (h+t+1) ∨ Odd (d h x t)) :
    Odd (d h x (t+1)) := by
  have z := step hx t
  have g : 2 ∣ (d h x t).gcd (h+t+1) ↔ 2 ∣ d h x t ∧ 2 ∣ h+t+1 :=
    Nat.dvd_gcd_iff
  rw [Nat.odd_iff]
  rcases he with ⟨i,q⟩|⟨i,q⟩ <;> omega

lemma start (hx : h < x) (hh : 0 < h) (ne : x ≠ h+2) (nz : h ≠ 1 ∨ x ≠ 2) :
    3 ≤ d h x 2 ∧ Odd (d h x 2) := by
  have q : Odd (d h x 2) := by
    apply parity hx 1
    by_cases e : Even (h+1+1)
    · exact Or.inl e
    · right; apply parity hx 0;left; rw [Nat.even_iff] at *;omega
  refine ⟨?_,q⟩
  have u : 2 ≤ d h x 1 := by
    by_cases b : x = h+1
    · have w := step hx 0
      change d h x 1 + 1 = _ at w
      rw [show d h x 0 = 0 by simp [d,a,b],Nat.gcd_zero_left] at w
      omega
    · have : d h x 0 ≤ d h x 1 := inc hx 0
      have : d h x 0 = x - (h+1) := by simp [d,a]
      omega
  have : d h x 1 ≤ d h x 2 := inc hx 1
  rw [Nat.odd_iff] at q
  omega
end Row
