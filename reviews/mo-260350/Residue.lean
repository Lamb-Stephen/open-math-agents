import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Ratios

def term (b i : ℕ) := b^i - 1
lemma grow {b : ℕ} (hb : 2 ≤ b) : StrictMono (term b) := by
  intro i j h
  have a : b^i < b^j := Nat.pow_lt_pow_right (by omega) h
  have z : 0 < b^i := pow_pos (by omega) _
  unfold term
  omega

lemma remainder {b i j : ℕ} (hb : 2 ≤ b) (_hi : 0 < i) (hj : 0 < j) (h : i ≠ j)
    (sz : j < 2*i) :
    ∃ r, 0 < r ∧ b*r < term b i ∧ term b j ≡ r [MOD term b i] := by
  have a : ∀ l, 0 < l → l < i → 0 < term b l ∧ b*term b l < term b i := by
    intro l hl lt
    have t := grow hb hl
    have u : b^(l+1) ≤ b^i := Nat.pow_le_pow_right (by omega) lt
    rw [pow_succ'] at u
    have v : 0 < b^l := pow_pos (by omega) _
    simp only [term,pow_zero,Nat.sub_self] at *
    constructor
    · exact t
    · rw [Nat.mul_sub,mul_one]
      have z : 1 ≤ b^l := v
      have := Nat.mul_le_mul_left b z
      rw [mul_one] at this
      omega
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨p,q⟩ := a (j-i) (by omega) (by omega)
    refine ⟨_,p,q,?_⟩
    have e : term b j = term b (j-i) + b^(j-i)*term b i := by
      unfold term
      rw [Nat.mul_sub,mul_one,← pow_add,Nat.sub_add_cancel h.le]
      have u : b^(j-i) ≤ b^j := Nat.pow_le_pow_right (by omega) (by omega)
      have w : 0 < b^(j-i) := pow_pos (by omega) _
      omega
    rw [e]
    simp [Nat.ModEq]
  · exact ⟨_,(a j hj h).1,(a j hj h).2,Nat.ModEq.refl _⟩

end Ratios
