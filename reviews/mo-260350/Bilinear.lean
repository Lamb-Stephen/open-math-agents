import Energy
namespace Ratios
open ZMod AddChar Finset Real
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma bilinear (S T : Finset (ZMod p)) (h : T.card = S.card) (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x ∈ T, wave S a x‖ ≤ S.card * √p := by
  have d := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun x => ‖wave S a x‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,h] at d
  have u : ∑ x ∈ T, ‖wave S a x‖^2 ≤ S.card * (p:ℝ) := by
    rw [← energy S a ha]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have e := d.trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))
  apply (norm_sum_le _ _).trans
  have g : ((S.card:ℝ)*√p)^2 = S.card*((S.card:ℝ)*p) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)];ring
  rw [← g] at e
  exact le_of_sq_le_sq e (by positivity)

def score (t : ZMod p) : ℝ := (stdAddChar (2*t)).re - 2*(stdAddChar t).im

lemma estimate (S T : Finset (ZMod p)) (h : T.card = S.card) (hp : 2 < p) :
    ∑ x ∈ T, ∑ y ∈ S, score (y*x) ≤ 3 * S.card * √p := by
  have a : (2 : ZMod p) ≠ 0 := by
    have g : (2:ℕ) % p = 2 := Nat.mod_eq_of_lt hp
    intro e
    have t := congrArg ZMod.val e
    rw [show (2:ZMod p) = ((2:ℕ):ZMod p) by norm_num,ZMod.val_natCast,g,ZMod.val_zero] at t
    omega
  have b := (Complex.abs_re_le_norm _).trans (bilinear S T h 2 a)
  have c := (Complex.abs_im_le_norm _).trans (bilinear S T h 1 one_ne_zero)
  simp only [wave,Complex.re_sum,Complex.im_sum,one_mul,mul_assoc] at b c
  simp only [score,sum_sub_distrib,← Finset.mul_sum]
  linarith [(abs_le.mp b).2,(abs_le.mp c).1]
end
end Ratios
