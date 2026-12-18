import Mass
open SimpleGraph Finset
namespace Special
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem fraction (g : Chordal G) (k : ℕ) :
    (k:ℝ)*n ≤ (k+1:ℝ)*goodCount G (k+2) := by
  classical
  obtain ⟨e,h⟩ := g
  have u := sum_le_sum (s:=univ) (fun j _ => receive G e h (k+2) (by omega) j)
  rw [sum_comm,← sum_filter,sum_const,nsmul_eq_mul] at u
  have a := u.trans (sum_le_sum (fun i _ => unit G e h i))
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at a
  let bad := fun j => (k+2)*loc G j < deg G j
  have b : (univ.filter bad).card + goodCount G (k+2) = n := by
    have z := card_filter_add_card_filter_not (s:=univ) bad
    simp only [bad,not_lt,card_univ,Fintype.card_fin] at z
    exact z
  have z : ((univ.filter bad).card:ℝ) + goodCount G (k+2) = n := by exact_mod_cast b
  push_cast at a
  change ((univ.filter bad).card:ℝ) * ((k:ℝ)+2-1) ≤ n at a
  linarith [congrArg (fun x : ℝ => (k:ℝ)*x) z]
end Special
