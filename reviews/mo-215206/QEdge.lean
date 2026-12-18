import Steps
namespace Lattice
set_option maxHeartbeats 1200000
lemma boundEdge (a : ℤ) (ha : |a| ≤ 1) (u : D → ℝ) :
    sq (step false a u) ≤ (base false * w false a)^2 * sq u := by
  have b : a = -1 ∨ a = 0 ∨ a = 1 := by
    obtain ⟨l,h⟩ := abs_le.mp ha
    omega
  rcases b with rfl|rfl|rfl
  · norm_num [sq,step,D,Fin.sum_univ_three,cell,w,factor,base,val]
    linarith only [sq_nonneg ((1)*u 0 + (-43040/174369)*u 1 + (-40000/174369)*u 2),
      sq_nonneg ((1)*u 1 + (-59754584000/73131774383)*u 2),
      sq_nonneg ((1)*u 2)]
  · norm_num [sq,step,D,Fin.sum_univ_three,cell,w,factor,base,val]
    split
    · rename_i h; exact False.elim ((by decide : ¬ (2:Fin 3)=0) h)
    linarith only [sq_nonneg ((1)*u 0 + (-5380000000/10117515209)*u 1 + (-2500000000/10117515209)*u 2),
      sq_nonneg ((1)*u 1 + (-67882231824420000000/48125925981846313681)*u 2),
      sq_nonneg ((1)*u 2)]
  · norm_num [sq,step,D,Fin.sum_univ_three,cell,w,factor,base,val]
    linarith only [sq_nonneg ((1)*u 0 + (-2152000/2201449)*u 1 + (-1000000/2201449)*u 2),
      sq_nonneg ((1)*u 1 + (-645822732000/345246099943)*u 2),
      sq_nonneg ((1)*u 2)]
end Lattice


