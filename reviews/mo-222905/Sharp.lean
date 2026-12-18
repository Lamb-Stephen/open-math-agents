import Shortcut
import ExampleLaw
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sharp {Y : Ω → ℕ} {p : ℝ} (h : Geo μ Y p) (t : ℕ) (r : 1/p ≤ t) :
    d2 (connected t) (param p) - d1 μ (connected t) (delay Y) = (1-p)^t/p := by
  unfold d1
  rw [bill p t r,← mean h,← integral_sub (integrable h) (bestInt (valid h) _)]
  have eq : (fun w => (Y w:ℝ) - best (connected t) (delay Y) w) =
      fun w => ((Y w-t:ℕ):ℝ) := by
    funext w
    rw [fastest]
    rcases le_total (Y w) t with a|a
    · rw [min_eq_left (by exact_mod_cast a),sub_self,Nat.sub_eq_zero_of_le a,Nat.cast_zero]
    · rw [min_eq_right (by exact_mod_cast a),Nat.cast_sub a]
  rw [eq]; exact excess h t

theorem large (m : ℕ) (hm : 0<m) :
    let t := 2*m
    let p := 1/(t:ℝ)
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧
      (∀ e, Geo ν (delay (fun x => x+1) e) (param p e)) ∧
      d2 (connected t) (param p) = t ∧
      (t:ℝ)/4 ≤ d2 (connected t) (param p) - d1 ν (connected t) (delay (fun x => x+1)) := by
  intro t p
  have mp : 0 < (m:ℝ) := by positivity
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (show 1≤t by unfold t;omega)
  have pp : 0<p := by unfold p t;positivity
  have pu : p≤1 := (one_div_le_one_div_of_le zero_lt_one tp).trans (by norm_num)
  have pr : 1/p = (t:ℝ) := by simp [p]
  obtain ⟨ν,hν,u⟩ := exists_law p pp pu
  refine ⟨ν,hν,valid u,(bill p t pr.le).trans pr,?_⟩
  have q : (1:ℝ)/2 ≤ (1-p)^m := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -p) m)
    unfold p t;push_cast;field_simp;linarith
  have e : (1-p)^t = ((1-p)^m)^2 := by unfold t;rw [Nat.mul_comm,pow_mul]
  rw [sharp u t pr.le,e,div_eq_mul_one_div _ p,pr]
  have z : 1/4 ≤ ((1-p)^m)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right z (show 0≤(t:ℝ) by linarith)]
end
end Routes
