import Square
namespace MinMat
variable {n : ℕ}

theorem cube (h : 2 ≤ n) (i : Fin n) :
    (D n ^ 3) i i =
    20 - (if i = ⟨0,by omega⟩ then 6 else 0) -
      (if i = ⟨n-1,by omega⟩ then 15 else 0) -
      (if i = ⟨n-2,by omega⟩ then 1 else 0) := by
  rw [pow_succ',sq,row,square]
  by_cases l : 0 < i.val
  · rw [dif_pos l,neighbor (⟨i.val-1,by omega⟩ : Fin n) i (Or.inl (Nat.sub_add_cancel l))]
    by_cases r : i.val+1 < n
    · rw [dif_pos r,neighbor (⟨i.val+1,r⟩ : Fin n) i (Or.inr rfl)]
      simp only [d,Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · rw [dif_neg r]
      simp only [d,Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
  · have r : i.val+1 < n := by omega
    rw [dif_neg l,dif_pos r,neighbor (⟨i.val+1,r⟩ : Fin n) i (Or.inr rfl)]
    simp only [d,Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

theorem total (n : ℕ) (h : 2 ≤ n) : ((M n)⁻¹ ^ 3).trace = 20 * (n : ℚ) - 22 := by
  rw [inverse,Matrix.trace]
  simp only [Matrix.diag_apply,cube h,Finset.sum_sub_distrib]
  simp
  ring
end MinMat
