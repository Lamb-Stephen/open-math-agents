import Flat
namespace Oscillation
open Metric Set
variable {E F : Type*} [NormedAddCommGroup E] [ns : NormedSpace ℝ E]
  [ProperSpace E] [MetricSpace F] {U : Set E} {f : E → F} {M : ℝ}

include ns in
theorem propagate (hc : ContinuousOn f U) (hm : 0 ≤ M) (h : Witness U f M)
    (x : E) (r R : ℝ) (hr : 0 < r) (sub : ball x R ⊆ U)
    (flat : ∀ z ∈ ball x r, f z = f x) :
    ∀ y ∈ ball x R, f y = f x := by
  intro y hy
  let d := dist y x
  have hd : d < R := hy
  let s := min r ((R-d)/4)
  have sp : 0 < s := lt_min hr (by linarith)
  have sr : s ≤ r := min_le_left _ _
  have sb : s ≤ (R-d)/4 := min_le_right _ _
  have chain (m : ℕ) (v : E) (hv : dist v x ≤ d) (hl : dist v x ≤ m*s) :
      ∀ u ∈ ball v s, f u = f x := by
    induction m generalizing v with
    | zero =>
      simp at hl
      subst v
      exact fun u hu => flat u (ball_subset_ball sr hu)
    | succ m ih =>
      have hs : dist v x ≤ m*s + s := by push_cast at hl;linarith
      obtain ⟨w,hw,hw',hwv⟩ : ∃ w : E, dist w x ≤ d ∧ dist w x ≤ m*s ∧ dist w v ≤ s := by
        by_cases e : dist v x ≤ s
        · exact ⟨x,by rw [dist_self];unfold d;exact dist_nonneg,
            by rw [dist_self];positivity,by rwa [dist_comm]⟩
        have p : 0 < dist v x := by linarith
        let c := s / dist v x
        have cp : 0 < c := by unfold c; positivity
        have cu : c ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
        have ce : c*dist v x = s := div_mul_cancel₀ _ p.ne'
        refine ⟨AffineMap.lineMap v x c,?_⟩
        rw [dist_lineMap_right,dist_lineMap_left,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_pos cp,abs_of_nonneg (by linarith : 0 ≤ 1-c)]
        constructor <;> [skip;constructor] <;> linarith
      have hwf := ih w hw hw'
      have ew : f w = f x := hwf w (mem_ball_self sp)
      have sub' : ball w (4*s) ⊆ U := by
        intro u hu
        apply sub
        rw [mem_ball] at hu ⊢
        linarith [dist_triangle u w x]
      have h2 := expand_flat hc hm h w s sp sub' (fun u hu => (hwf u hu).trans ew.symm)
      intro u hu
      apply Eq.trans _ ew
      apply h2
      rw [mem_ball] at hu ⊢
      linarith [dist_triangle u v w,dist_comm v w]
  obtain ⟨m,hm'⟩ := exists_nat_gt (d / s)
  exact chain m y le_rfl ((div_lt_iff₀ sp).mp hm').le y (mem_ball_self sp)
end Oscillation
