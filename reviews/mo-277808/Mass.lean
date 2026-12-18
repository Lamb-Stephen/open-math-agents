import OrderGraph
open SimpleGraph Finset
namespace Special
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))

def mass (i j : Fin n) : ℝ := if j ∈ later G e i then (loc G j : ℝ)⁻¹ else 0

lemma unit (h : perfect G e) (i : Fin n) : ∑ j, mass G e i j ≤ 1 := by
  unfold mass
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  by_cases z : (later G e i).card = 0
  · simp [card_eq_zero.mp z]
  have p : 0 < ((later G e i).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  calc
    _ ≤ ∑ _j ∈ later G e i, ((later G e i).card:ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le p (by exact_mod_cast source G e h i j (mem_insert_of_mem hj))
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ p.ne']

lemma receive (h : perfect G e) (k : ℕ) (hk : 1 ≤ k) (j : Fin n) :
    (if k*loc G j < deg G j then (k:ℝ)-1 else 0) ≤ ∑ i, mass G e i j := by
  split
  · next b =>
    have d := source G e h j j (mem_insert_self _ _)
    rw [splitDeg G e] at b
    have l : 0 < loc G j := by
      have q : 0 < (earlier G e j).card := by
        nlinarith
      obtain ⟨i,hi⟩ := card_pos.mp q
      have u := (inc G e).mp hi
      exact (card_pos.mpr ⟨j,u⟩).trans_le (source G e h i j (mem_insert_of_mem u))
    have u : k*loc G j ≤ (earlier G e j).card + loc G j := by omega
    have a : (k:ℝ)*loc G j ≤ ((earlier G e j).card:ℝ) + loc G j := by exact_mod_cast u
    unfold mass
    simp_rw [← inc G e]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,← div_eq_mul_inv,
      le_div_iff₀ (by exact_mod_cast l)]
    linarith
  · apply sum_nonneg
    intro i _
    unfold mass
    split <;> positivity
end
end Special
