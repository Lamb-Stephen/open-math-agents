import Sharp
import Diamond
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {P : Finset (Finset E)} {X : E → Ω → ℕ} {p : E → ℝ}

open Filter Topology
theorem vanishing {Y : Ω → ℕ} {p : ℝ} (h : Geo μ Y p) :
    Tendsto (fun t : ℕ => d2 (connected t) (param p) - d1 μ (connected t) (delay Y))
      atTop (𝓝 0) := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h.le)
    (show 1-p<1 by linarith [h.pos])).div_const p
  rw [zero_div] at z
  apply z.congr'
  obtain ⟨m,hm⟩ := exists_nat_gt (1/p)
  filter_upwards [eventually_ge_atTop m] with t ht
  exact (sharp h t (hm.le.trans (by exact_mod_cast ht))).symm

theorem main [DecidableEq E] (h : ∀ e, Geo μ (X e) (p e)) {R A : Finset E}
    (ref : R ∈ P) (L : ℕ)
    (d : ∀ Q ∈ P, R \ Q ⊆ A ∧ L*(R \ Q).card ≤ (Q \ R).card) (ne : P.Nonempty) :
    0 ≤ d2 ne p - d1 μ ne X ∧
    d2 ne p - d1 μ ne X ≤ ∑ e ∈ A, (1-p e)^L/p e := by
  refine detour (t:=fun _ => L) h ref ?_ ne
  intro Q hq
  simpa [mul_comm] using d Q hq

#print axioms main
#print axioms detour
#print axioms sharp
#print axioms large
#print axioms ambiguity
#print axioms vanishing
end
end Routes
