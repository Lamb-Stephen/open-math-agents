import MinMat
namespace MinMat
variable {n : ℕ}

theorem diag (i : Fin n) : D n i i = d i := by
  simp only [D,Matrix.of_apply,Fin.ext_iff]
  split_ifs <;> first | omega | ring

theorem near (i j : Fin n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    D n i j = -1 := by
  simp only [D,Matrix.of_apply,Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

theorem entry (i j : Fin n) : D n i j =
    if i.val = j.val then d j else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  simp only [D,Matrix.of_apply,Fin.ext_iff,d]
  split_ifs <;> first | omega | norm_num

theorem square (i : Fin n) : (D n * D n) i i =
    d i * d i + (if 0 < i.val then 1 else 0) + (if i.val+1 < n then 1 else 0) := by
  rw [row,diag]
  simp only [entry,or_true,if_true]
  split_ifs <;> first | omega | ring

theorem neighbor (i j : Fin n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (D n * D n) i j = -d i - d j := by
  rw [row,near i j h]
  simp only [entry]
  split_ifs <;> first | omega | ring
end MinMat
