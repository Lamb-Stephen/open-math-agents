import Network
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {P : Finset (Finset E)} {X : E → Ω → ℕ} {p : E → ℝ}

variable [DecidableEq E]
def tolls (P : Finset (Finset E)) (R A : Finset E) (t : E → ℕ) :=
  ∀ Q ∈ P, R \ Q ⊆ A ∧ (∑ e ∈ R \ Q, t e) ≤ (Q \ R).card

lemma pathGap (h : ∀ e, Geo μ (X e) (p e)) {R A : Finset E} {t : E → ℕ}
    (b : tolls P R A t) (w : Ω) {Q : Finset E} (hq : Q ∈ P) :
    time X R w - time X Q w ≤ ∑ e ∈ A, ((X e w-t e:ℕ):ℝ) := by
  obtain ⟨sub,less⟩ := b Q hq
  have x : ∑ e ∈ R \ Q, (X e w:ℝ) ≤
      (∑ e ∈ R \ Q, (t e:ℝ)) + (∑ e ∈ A, ((X e w-t e:ℕ):ℝ)) := by
    refine le_trans ?_ (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)))
    rw [← sum_add_distrib]
    exact sum_le_sum fun e _ => by exact_mod_cast (show X e w ≤ t e+(X e w-t e) by omega)
  have y : ∑ e ∈ R \ Q, (t e:ℝ) ≤ ∑ e ∈ Q \ R, (X e w:ℝ) := by
    have a : ∑ e ∈ R \ Q, (t e:ℝ) ≤ (Q \ R).card := by exact_mod_cast less
    refine a.trans ?_
    simpa using sum_le_sum (s:=Q \ R) (f:=fun _ => (1:ℝ)) (g:=fun e => (X e w:ℝ))
      (fun e _ => by exact_mod_cast (h e).one w)
  unfold time
  rw [← sum_inter_add_sum_sdiff R Q,← sum_inter_add_sum_sdiff Q R,inter_comm Q R]
  linarith

theorem detour (h : ∀ e, Geo μ (X e) (p e)) {R A : Finset E} {t : E → ℕ}
    (ref : R ∈ P) (b : tolls P R A t) (ne : P.Nonempty) :
    0 ≤ d2 ne p - d1 μ ne X ∧
    d2 ne p - d1 μ ne X ≤ ∑ e ∈ A, (1-p e)^(t e)/p e := by
  refine ⟨sub_nonneg.mpr (lower h ne),?_⟩
  have cost : d2 ne p ≤ price p R := inf'_le _ ref
  refine (sub_le_sub cost (le_refl (d1 μ ne X))).trans ?_
  rw [← priceEq h]
  unfold d1
  rw [← integral_sub (pathInt h R) (bestInt h ne)]
  have i := fun e (_ : e ∈ A) => excessInt (h e) (t e)
  refine le_trans (integral_mono ((pathInt h R).sub (bestInt h ne)) (integrable_finsetSum A i) ?_) ?_
  · intro w
    obtain ⟨Q,hq,e⟩ := exists_mem_eq_inf' ne (fun Q => time X Q w)
    change time X R w - best ne X w ≤ _
    rw [best,e]
    exact pathGap h b w hq
  · rw [integral_finsetSum A i]
    exact le_of_eq (sum_congr rfl fun e _ => excess (h e) _)
end
end Routes
