import Plan
namespace Smooth
open Finset
noncomputable section
namespace Plan
variable (g : Plan)

lemma initial (n : ℕ) (h : n≤g.R) : g.stage n = seed g.R := by
  induction n with
  | zero => rw [stage]
  | succ n ih =>
    funext x
    rw [update,g.idle (by omega),zero_mul,add_zero,ih (by omega)]

lemma cancel (n : ℕ) (hn : 0<n) : L n (g.stage (n+1)) = 0 := by
  by_cases h : g.R ≤ n
  · have site := g.site n h
    have kp : g.K n ≤ n := by have := (site_pos (g.big n h) site).2;omega
    have off (j : ℕ) (ne : j ≠ g.K n) : pulse n (g.K n) ((j:ℝ)/n) = 0 := by
      by_contra e
      exact ne (isolated hn site (by omega) e).2
    have delta : L n (g.stage (n+1)) =
        L n (g.stage n) + weight n (g.K n) * g.a n := by
      unfold L
      simp only [update,mul_add,sum_add_distrib]
      congr 1
      rw [sum_eq_single_of_mem (g.K n) (mem_range.mpr (by omega))]
      · rw [peak hn,mul_one]
      · intro j _ ne
        rw [off j ne,mul_zero,mul_zero]
    rw [delta,a,coefficient,if_pos h,amp,mul_div_cancel₀ _ (wne kp),add_neg_cancel]
  · rw [initial g (n+1) (by omega)]
    exact sum_eq_zero fun j _ => by rw [seed_miss g.pos hn (by omega),mul_zero]

lemma finite (n : ℕ) (x : ℝ) : g.stage n x = seed g.R x +
    ∑ m ∈ range n, g.a m*pulse m (g.K m) x := by
  induction n with
  | zero => simp [stage]
  | succ n ih => rw [update,ih,sum_range_succ,add_assoc]

lemma lock {n : ℕ} (hn : 0<n) (j m : ℕ) (lt : n<m) :
    g.a m*pulse m (g.K m) ((j:ℝ)/n) = 0 := by
  by_cases h : g.R ≤ m
  · have z : pulse m (g.K m) ((j:ℝ)/n) = 0 := by
      by_contra p
      exact lt.ne (isolated hn (g.site m h) (by omega) p).1
    rw [z,mul_zero]
  · rw [idle g (by omega),zero_mul]
end Plan
end
end Smooth
