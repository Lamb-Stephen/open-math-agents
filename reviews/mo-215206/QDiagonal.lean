import Steps
namespace Lattice
set_option maxHeartbeats 1200000
lemma boundDiagonal (a : ℤ) (ha : |a| ≤ 1) (u : D → ℝ) :
    sq (step true a u) ≤ (base true * w true a)^2 * sq u := by
  have b : a = -1 ∨ a = 0 ∨ a = 1 := by
    obtain ⟨l,h⟩ := abs_le.mp ha
    omega
  rcases b with rfl|rfl|rfl
  · norm_num [sq,step,D,Fin.sum_univ_three,cell,w,factor,base,val]
    linarith only [sq_nonneg ((1)*u 0),
      sq_nonneg ((1)*u 1 + (-1)*u 2)]
  · norm_num [sq,step,D,Fin.sum_univ_three,cell,w,factor,base,val]
    split
    · rename_i h; exact False.elim ((by decide : ¬ (2:Fin 3)=0) h)
    linarith only [sq_nonneg ((1)*u 0 + (-238000000/437565721)*u 1 + (-100000000/437565721)*u 2),
      sq_nonneg ((1)*u 1 + (-127940641598000000/91063188094249841)*u 2),
      sq_nonneg ((1)*u 2)]
  · norm_num [sq,step,D,Fin.sum_univ_three,cell,w,factor,base,val]
    linarith only [sq_nonneg ((1)*u 0 + (-1)*u 1),
      sq_nonneg ((1)*u 2)]
end Lattice


