import SieveError
namespace Smooth
open Finset
noncomputable section

lemma interval {n : ℕ} (hn : 0<n) (x y : ℕ)
    (len : 2*(6:ℝ)^n.primeFactors.card < (y:ℝ)-x) :
    ∃ i, x<i ∧ i≤y ∧ n.Coprime i := by
  let S := n.primeFactors
  have p : primes S := fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨r,hr,_,b,h⟩ := sieve_err p
  have rp : 0 < r := by
    by_contra! q
    rw [le_antisymm q hr,mul_zero] at b
    norm_num at b
  have a : 2*3^S.card < ((y:ℝ)-x)*r := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right len rp)
    change _ ≤ 2*6^S.card*r
    rw [show (6:ℝ)=3*2 by norm_num,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (3:ℝ)^S.card by positivity)]
  have more : (clean S x).card < (clean S y).card := by
    suffices ((clean S x).card:ℝ) < (clean S y).card by exact_mod_cast this
    linarith [(abs_le.mp (h x)).2,(abs_le.mp (h y)).1]
  obtain ⟨i,hi,out⟩ := not_subset.mp (mt card_le_card (not_le.mpr more))
  obtain ⟨u,v⟩ := mem_filter.mp hi
  obtain ⟨w,z⟩ := mem_Icc.mp u
  exact ⟨i,lt_of_not_ge (fun e => out (mem_filter.mpr ⟨mem_Icc.mpr ⟨w,e⟩,v⟩)),z,
    Nat.coprime_of_dvd fun p hp dv => v p (hp.mem_primeFactors dv hn.ne')⟩
end
end Smooth
