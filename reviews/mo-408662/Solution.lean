import Equality
import Mathlib.Analysis.Calculus.MeanValue
namespace Sampling
open Set
noncomputable section
theorem main {n : ℕ} (hn : 0<n) (F F' : ℝ → ℂ) {T L : ℝ} (ht : 0 ≤ T)
    (hf : ∀ x ∈ Icc 0 T, HasDerivWithinAt F (F' x) (Icc 0 T) x)
    (bound : ∀ x ∈ Ico 0 T, ‖F' x‖ ≤ L) :
    ∃ (s : Fin n → ℝ) (t : Fin (n+n) → ℝ),
      spectrum n (grid F T n) s ∧ spectrum (2*n) (grid F T (2*n)) t ∧
      (∀ i : Fin n, |t (Fin.castAdd n i)/(2*n) - s i/n| ≤
        (L*T+‖F 0-F T‖) / Real.sqrt 2 / (2*n)) ∧
      ∀ i : Fin n, t (Fin.natAdd n i)/(2*n) ≤
        (L*T+‖F 0-F T‖) / Real.sqrt 2 / (2*n) := by
  have h : smoothBound F T L := by
    intro a b ha hab hb
    have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
    exact norm_image_sub_le_of_norm_deriv_le_segment' (f' := F')
      (fun x hx => (hf x (sub hx)).mono sub)
      (fun x hx => bound x ⟨ha.trans hx.1,hx.2.trans_le hb⟩) b ⟨hab,le_rfl⟩
  obtain ⟨s,t,p,q,r⟩ := signal hn F ht h
  have pn : (0:ℝ)<n := by positivity
  have pd : 0 ≤ (2:ℝ)*n := by positivity
  refine ⟨s,t,p,q,?_,?_⟩
  · intro i
    have u := r (Fin.castAdd n i)
    rw [padded,Fin.append_left] at u
    rw [show t (Fin.castAdd n i)/(2*n)-s i/n =
        (t (Fin.castAdd n i)-2*s i)/(2*n) by field_simp,
        abs_div,abs_of_nonneg pd]
    exact div_le_div_of_nonneg_right u pd
  · intro i
    have u := r (Fin.natAdd n i)
    rw [padded,Fin.append_right,sub_zero,abs_of_nonneg (q.2.1 _)] at u
    exact div_le_div_of_nonneg_right u pd
#print axioms sharp
#print axioms main
#print axioms signal
#print axioms dataBound
end
end Sampling
