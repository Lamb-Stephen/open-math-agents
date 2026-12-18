import Induction
import Correct
import Summation
import Knots
namespace Smooth
open Finset
noncomputable section
namespace Plan
variable (g : Plan)

open scoped ContDiff
def F (x : ℝ) := seed g.R x + ∑' n, g.a n * pulse n (g.K n) x

theorem smooth : ContDiff ℝ ∞ g.F := (seed_smooth _).add (series g.K g.fast)

lemma on_grid {n : ℕ} (hn : 0<n) (j : ℕ) :
    g.F ((j:ℝ)/n) = g.stage (n+1) ((j:ℝ)/n) := by
  rw [F,finite]
  congr 1
  exact tsum_eq_sum (fun m hm => g.lock hn j m (by simp at hm;omega))

theorem equations (n : ℕ) (hn : 0<n) :
    dividedDifference (fun j => g.F ((j:ℝ)/n)) (fun j => (j:ℝ)/n) n 0 = 0 := by
  apply vanish
  rw [← cancel g n hn]
  exact sum_congr rfl fun j _ => by rw [g.on_grid hn]

lemma off {x : ℝ} (h : x ≤ 1/16 ∨ 1/2 ≤ x) : g.F x = seed g.R x := by
  have z (n : ℕ) : g.a n * pulse n (g.K n) x = 0 := by
    by_cases p : g.R ≤ n
    · have r : pulse n (g.K n) x = 0 := by
        by_contra b
        obtain ⟨u,v⟩ := pulse_zone (g.big n p) (g.site n p) b
        rcases h with w|w <;> linarith
      rw [r,mul_zero]
    · rw [g.idle (by omega),zero_mul]
  simp [F,z]

lemma nonzero : ∃ x ∈ Set.Icc (0:ℝ) 1, g.F x = 1 := by
  have p := seed_peak g.pos
  obtain ⟨a,_,b⟩ := seed_zone g.pos (show seed g.R (anchor g.R) ≠ 0 by rw [p];norm_num)
  exact ⟨_,⟨a.le,by linarith⟩,(g.off (Or.inl b.le)).trans p⟩

lemma flat {x : ℝ} (h : 1/2 ≤ x) : g.F x = 0 := by
  rw [g.off (Or.inr h)]
  by_contra ne
  linarith [(seed_zone g.pos ne).2.2]
end Plan
end
end Smooth
