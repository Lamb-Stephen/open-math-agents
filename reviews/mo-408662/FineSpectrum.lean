import Levels
namespace Sampling
open Matrix Finset Polynomial
noncomputable section

def arranged (n : ℕ) (c : ℕ → ℂ) (ζ : ℂ) (e : Equiv.Perm (Fin n)) :=
  Fin.append (fun i => max (left n c ζ (e i)) (right n c ζ (e i)))
    (fun i => min (left n c ζ (e i)) (right n c ζ (e i)))

lemma finer {n : ℕ} (hn : 0<n) (c : ℕ → ℂ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*n))
    (e : Equiv.Perm (Fin n)) :
    spectrum (2*n) c (desc (arranged n c ζ e)) := by
  apply sorted_spectrum
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i;rw [arranged,Fin.append_left]; exact le_max_of_le_left (norm_nonneg _)
    · intro i;rw [arranged,Fin.append_right]; exact le_min (norm_nonneg _) (norm_nonneg _)
  rw [gram_spectrum _ (by omega) _ ζ hz]
  let F : ℝ → Polynomial ℂ := fun t => X - C ((t^2:ℝ):ℂ)
  let G (j : ℕ) := F ‖transform (2*n) c (ζ^j)‖
  change (∏ i : Fin (2*n), G i.val) = ∏ i, F (arranged n c ζ e i)
  rw [Fin.prod_univ_eq_prod_range G, two_mul n,prod_range_add,
      ← Fin.prod_univ_eq_prod_range G, ← Fin.prod_univ_eq_prod_range (fun i => G (n+i)),
      Fin.prod_univ_add,← prod_mul_distrib,← prod_mul_distrib]
  symm
  apply Fintype.prod_equiv e
  intro i
  rw [arranged,Fin.append_left,Fin.append_right]
  have r : G (n+(e i).val) = F (right n c ζ (e i)) := by
    unfold G right
    rw [pow_add,minus hn hz,neg_one_mul]
  rw [r]
  change _ = F (left n c ζ (e i))*_
  rcases le_total (left n c ζ (e i)) (right n c ζ (e i)) with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm]
  · rw [max_eq_left h,min_eq_right h]
end
end Sampling
