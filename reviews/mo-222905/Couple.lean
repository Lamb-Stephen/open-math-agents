import ExampleLaw
import Mathlib.MeasureTheory.Measure.Prod
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def side (b : Bool) : Set ℕ := if b then {0} else {n | 0<n}
open scoped Classical
def coin (b : Bool) (w : ℕ × ℕ) : ℕ := if w.1 ∈ side b then w.2+2 else 1

lemma opposite : ∃ ν : Measure (ℕ × ℕ), IsProbabilityMeasure ν ∧
    (∀ b, Geo ν (coin b) (1/2)) ∧ (∀ w, min (coin false w) (coin true w) = 1) := by
  obtain ⟨μ,hμ,r⟩ := exists_law (1/2) (by norm_num) (by norm_num)
  have mass (b : Bool) : μ.real (side b) = 1/2 := by
    have m : μ.real (side false) = 1/2 := by
      have u := r.tail 1
      norm_num [side] at u ⊢
      exact u
    cases b
    · exact m
    · have v : side true = (side false)ᶜ := by ext i;simp [side]
      rw [v,probReal_compl_eq_one_sub (by exact Set.to_countable _ |>.measurableSet),m]
      norm_num
  refine ⟨μ.prod μ,inferInstance,?_,?_⟩
  · intro b
    refine ⟨by norm_num,by norm_num,measurable_of_countable _,?_,?_⟩
    · intro w;unfold coin; split <;> omega
    intro t
    cases t with
    | zero =>
      have z : {w | 0 < coin b w} = Set.univ := by ext w;simp [coin];split <;> omega
      rw [z];simp
    | succ t =>
      have z : {w | t+1 < coin b w} = (side b) ×ˢ {x : ℕ | t<x+1} := by
        ext w
        by_cases e : w.1 ∈ side b <;> simp [coin,e] <;> omega
      rw [z,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,mass,r.tail,pow_succ]
      ring
  · intro w
    by_cases p : w.1=0
    · simp [coin,side,p]
    · simp [coin,side,p,Nat.pos_of_ne_zero p]
end
end Routes
