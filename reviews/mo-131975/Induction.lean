import Plan
namespace Smooth
open Finset
noncomputable section
namespace Plan
variable (g : Plan)

lemma support (n m : ℕ) (hg : g.R ≤ m) (le : n ≤ m) : early m (g.K m) (g.stage n) := by
  induction n with
  | zero =>
    rw [stage]
    exact seed_early g.pos (g.big m hg) (g.site m hg)
  | succ n ih =>
    intro j h
    rw [update] at h
    by_cases z : g.stage n ((j:ℝ)/m) = 0
    · rw [z,zero_add] at h
      have a : g.R ≤ n := by
        by_contra! e
        rw [idle g e,zero_mul] at h
        contradiction
      exact later (g.big n a) (g.site n a) (g.site m hg) le (right_ne_zero_of_mul h)
    · exact ih (by omega) j z

lemma est {n : ℕ} (hf : ∀ x, |g.stage n x| ≤ 2) : |g.a n| ≤ limitA n := by
  by_cases p : g.R ≤ n
  · rw [a,coefficient,if_pos p]
    exact small_amp (site_pos (g.big n p) (g.site n p)).2 (support g n n p le_rfl) hf
  · rw [idle g (by omega),abs_zero];unfold limitA;positivity

lemma bounded (n : ℕ) : ∀ x, |g.stage n x| ≤ 2-1/(n+1:ℝ) := by
  induction n with
  | zero =>
    intro x
    rw [stage]
    norm_num
    exact seed_small _ _
  | succ n ih =>
    intro x
    have co : |g.a n| ≤ 1/(n+1:ℝ)-1/(n+2:ℝ) := by
      by_cases h : g.R ≤ n
      · exact (g.est (fun t => (ih t).trans (sub_le_self _ (by positivity)))).trans (g.tiny n h)
      · rw [idle g (by omega),abs_zero,sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [update,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have r := mul_le_of_le_one_right (abs_nonneg (g.a n)) (pulseBound n (g.K n) x)
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith [ih x]

lemma fast (n : ℕ) : |g.a n| ≤ limitA n :=
  g.est (fun x => (g.bounded n x).trans (sub_le_self _ (by positivity)))
end Plan
end
end Smooth
