import Variation
import Levels
import Mathlib.Tactic.FieldSimp
namespace Sampling
open Finset
noncomputable section

def grid (F : ℝ → ℂ) (T : ℝ) (n i : ℕ) := F (((i:ℝ)+1)*(T/n))
def smoothBound (F : ℝ → ℂ) (T L : ℝ) :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖F t - F s‖ ≤ L*(t-s)

lemma nested (F : ℝ → ℂ) (T : ℝ) {n : ℕ} (hn : 0<n) :
    old (grid F T (2*n)) = grid F T n := by
  funext i
  unfold old grid
  congr 1
  push_cast
  have p : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma grid_bound (F : ℝ → ℂ) {T L : ℝ} (ht : 0 ≤ T) (h : smoothBound F T L)
    {n : ℕ} (hn : 0<n) : variation n (grid F T n) ≤ L*T + ‖F 0-F T‖ := by
  let δ : ℝ := T/n
  have dp : 0 ≤ δ := by unfold δ;positivity
  have nd : (n:ℝ)*δ=T := mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  have dt : δ ≤ T := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have last : grid F T n (n-1) = F T := by
    unfold grid
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
    exact congrArg F nd
  have first : grid F T n 0 = F δ := by simp [grid,δ]
  have a : ‖F δ - F T‖ ≤ L*δ + ‖F 0-F T‖ := by
    have u := h 0 δ le_rfl dp dt
    linarith [norm_sub_le_norm_sub_add_norm_sub (F δ) (F 0) (F T)]
  have u : (∑ j ∈ range (n-1), ‖grid F T n (j+1)-grid F T n j‖) ≤
      ∑ _j ∈ range (n-1), L*δ := by
    apply sum_le_sum
    intro j hj
    have r : (j:ℝ)+1+1 ≤ n := by
      exact_mod_cast (show j+1+1 ≤ n by have := mem_range.mp hj;omega)
    have v := h ((j+1:ℝ)*δ) (((j:ℝ)+1+1)*δ) (by positivity)
      (by linarith) ((mul_le_mul_of_nonneg_right r dp).trans_eq nd)
    unfold grid
    push_cast
    change ‖F (((j:ℝ)+1+1)*δ) - F (((j:ℝ)+1)*δ)‖ ≤ _
    rw [show ((j:ℝ)+1+1)*δ - (j+1)*δ=δ by ring] at v
    exact v
  unfold variation
  rw [last,first]
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one] at u
  linarith [congrArg (fun t => L*t) nd]
end
end Sampling
