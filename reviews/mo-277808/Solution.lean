import Examples
import Fraction
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace Special

def Guaranteed (k : ℕ) (ε : ℝ) :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G → ε * (n : ℝ) ≤ (goodCount G k : ℝ)

theorem sharp (k : ℕ) (ε : ℝ) :
    Guaranteed (k+2) ε ↔ ε ≤ (k:ℝ)/(k+1) := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  rw [le_div_iff₀ hk]
  constructor
  · intro h
    by_contra! a
    have hp : 0 < ε := by
      by_contra! z
      have := mul_nonpos_of_nonpos_of_nonneg z hk.le
      linarith [(show (0:ℝ) ≤ k by positivity)]
    have hd : 0 < ε*((k:ℝ)+1)-k := by linarith
    obtain ⟨r,hr⟩ := exists_nat_gt (3/(ε*((k:ℝ)+1)-k))
    have rp : 0 < (r:ℝ) := lt_trans (by positivity) hr
    rw [div_lt_iff₀ hd] at hr
    have u := h _ (family k r) (chord _ _ _ _)
    have b := few k r (by exact_mod_cast rp)
    have c := u.trans (Nat.cast_le.mpr b)
    unfold size at c
    push_cast at c
    linarith only [c,mul_lt_mul_of_pos_left hr rp,mul_pos hp rp]
  · intro h n G hg
    apply le_of_mul_le_mul_left _ hk
    linarith only [fraction hg k,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

theorem main (k : ℕ) : (∃ ε : ℝ, 0 < ε ∧ Guaranteed k ε) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨ε,pos,h⟩
    by_contra! a
    have g : Guaranteed (0+2) ε := by
      intro n G hg
      apply (h n G hg).trans
      apply Nat.cast_le.mpr
      classical
      unfold goodCount
      apply Finset.card_le_card
      intro v hv
      obtain ⟨b,c⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨b,c.trans (Nat.mul_le_mul_right _ (by omega))⟩
    have d := (sharp 0 ε).mp g
    simp at d
    linarith
  · intro hk
    let a := k-2
    have eq : k=a+2 := by unfold a;omega
    have ha : 0 < a := by unfold a;omega
    rw [eq]
    exact ⟨(a:ℝ)/(a+1),by positivity,(sharp a _).mpr le_rfl⟩
end Special
#print axioms Special.main
#print axioms Special.sharp
#print axioms Special.fraction
#print axioms Special.few
