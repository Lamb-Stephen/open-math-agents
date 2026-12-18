import Geometric
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {P : Finset (Finset E)} {X : E → Ω → ℕ} {p : E → ℝ}

def time (X : E → Ω → ℕ) (Q : Finset E) (w : Ω) := ∑ e ∈ Q, (X e w:ℝ)
def price (p : E → ℝ) (Q : Finset E) := ∑ e ∈ Q, 1/p e
def best (ne : P.Nonempty) (X : E → Ω → ℕ) (w : Ω) := P.inf' ne (fun Q => time X Q w)
def d1 (μ : Measure Ω) (ne : P.Nonempty) (X : E → Ω → ℕ) := ∫ w, best ne X w ∂μ
def d2 (ne : P.Nonempty) (p : E → ℝ) := P.inf' ne (price p)

lemma pathInt (h : ∀ e, Geo μ (X e) (p e)) (Q : Finset E) : Integrable (time X Q) μ :=
  integrable_finsetSum Q fun e _ => integrable (h e)

lemma priceEq (h : ∀ e, Geo μ (X e) (p e)) (Q : Finset E) :
    (∫ w, time X Q w ∂μ) = price p Q := by
  unfold time price
  rw [integral_finsetSum Q (fun e _ => integrable (h e))]
  exact sum_congr rfl fun e _ => mean (h e)

-- Finite-minimum induction adapted from OMA mo-222905, Apache 2.0.
lemma bestInt (h : ∀ e, Geo μ (X e) (p e)) (ne : P.Nonempty) : Integrable (best ne X) μ := by
  classical
  unfold best
  induction P using Finset.induction_on with
  | empty => simp at ne
  | @insert a P _ ih =>
    by_cases b : P.Nonempty
    · simp only [inf'_insert b]
      exact (pathInt h a).inf (ih b)
    · rw [not_nonempty_iff_eq_empty] at b
      subst P
      simpa using pathInt h a

lemma lower (h : ∀ e, Geo μ (X e) (p e)) (ne : P.Nonempty) :
    d1 μ ne X ≤ d2 ne p := by
  apply Finset.le_inf'
  intro Q hQ
  rw [← priceEq h]
  exact integral_mono (bestInt h ne) (pathInt h Q) (fun w => inf'_le _ hQ)

lemma excessInt {Y : Ω → ℕ} {r : ℝ} (h : Geo μ Y r) (t : ℕ) :
    Integrable (fun w => ((Y w-t:ℕ):ℝ)) μ := by
  apply (integrable h).mono' (by have := h.measurable;fun_prop)
  filter_upwards with w
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast Nat.sub_le (Y w) t
end
end Routes
