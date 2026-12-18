import Network
import Couple
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Edge := Bool × Bool
def arm (b : Bool) : Finset Edge := {(b,false),(b,true)}
def diamond : Finset (Finset Edge) := {arm false,arm true}
lemma joins : diamond.Nonempty := ⟨_,mem_insert_self _ _⟩

lemma d2value : d2 joins (fun _ => 1/2) = 4 := by
  unfold d2
  simp only [diamond,inf'_insert (singleton_nonempty _),inf'_singleton]
  norm_num [price,arm]

def along (X : Bool → Ω → ℕ) (e : Edge) := X e.1
lemma fastestArm (X : Bool → Ω → ℕ) (w : Ω) :
    best joins (along X) w = 2*(min (X false w) (X true w):ℕ) := by
  unfold best
  simp only [diamond,inf'_insert (singleton_nonempty _),inf'_singleton]
  simp [time,arm,along,two_mul]
  rcases le_total (X false w) (X true w) with h|h
  · have a : (X false w:ℝ) ≤ X true w := by exact_mod_cast h
    simp [min_eq_left a, min_eq_left (add_le_add a a)]
  · have a : (X true w:ℝ) ≤ X false w := by exact_mod_cast h
    simp [min_eq_right a,min_eq_right (add_le_add a a)]

theorem ambiguity : ∃ (ν : Measure (ℕ × ℕ)) (U V : Edge → (ℕ × ℕ) → ℕ),
    IsProbabilityMeasure ν ∧ (∀ e, Geo ν (U e) (1/2)) ∧
    (∀ e, Geo ν (V e) (1/2)) ∧
    d2 joins (fun _ => 1/2) - d1 ν joins U = 0 ∧
    d2 joins (fun _ => 1/2) - d1 ν joins V = 2 := by
  obtain ⟨ν,hν,u,m⟩ := opposite
  refine ⟨ν,along (fun _ => coin false),along coin,hν,fun e => u false,fun e => u e.1,?_⟩
  unfold d1
  simp only [d2value,fastestArm,min_self,m,Nat.cast_one,mul_one]
  rw [integral_const_mul,mean (u false),integral_const]
  norm_num
end
end Routes
