import Decode
import Stable
open scoped Fin.NatCast
namespace Cycle
open Finset
variable {n : ℕ} [NeZero n]

open Kind

theorem thirdOK (hn : 4 ≤ n) (x : Bits n) :
    accepts third x ↔ Indep (vertices x) ∧ Stable (vertices x) := by
  unfold accepts
  rw [triple]
  have r : (1 : Fin n)+1=2 := by norm_num
  have t : (2 : Fin n)+1=3 := by norm_num
  have q : (2 : Fin n)+2=4 := by norm_num
  constructor
  · rintro ⟨u,_⟩
    have h : Indep (vertices x) := fun i => (u i).1
    refine ⟨h,stable_of_local hn ?_ ?_⟩
    · intro i hi
      have a := (u (i-1)).2.1
      rw [sub_add_cancel,← r,← add_assoc,sub_add_cancel] at a
      exact a.imp_right (Or.resolve_left · hi)
    · intro i hi
      have a := (u (i-2)).2.2
      rw [show i-2+1=i-1 by rw [← r]; abel,
        show i-2+3=i+1 by rw [← t,← add_assoc,sub_add_cancel],
        show i-2+4=i+2 by rw [← q,← add_assoc,sub_add_cancel]] at a
      simpa [prev h hi,h i hi] using a
  · rintro ⟨h,s⟩
    have d := dom_of_stable hn h s
    have p := pair_of_stable hn h s
    refine ⟨fun i => ⟨h i,?_,?_⟩,by simp [price]⟩
    · by_cases u : i+1 ∈ vertices x
      · exact Or.inr (Or.inl u)
      have a := d _ u
      rw [add_sub_cancel_right,add_assoc,r] at a
      exact a.imp_right Or.inr
    · by_cases u : i+2 ∈ vertices x
      · have a := p _ u
        rw [add_sub_cancel_right,add_assoc,q] at a
        exact a.imp_right (fun z => Or.inr (Or.inr z))
      have a := d _ u
      rw [show i+2-1=i+1 by rw [← r]; abel,add_assoc,t] at a
      exact Or.inr (a.imp_right Or.inl)

theorem weight (x : Bits n) (h : Indep (vertices x)) :
    2 * (vertices x).card + (∑ i ∈ range n, price tight (window x i)) = n := by
  let f : Fin n → ℕ := fun i => if x i then 1 else 0
  have c : ∑ i, f i = (vertices x).card := by simp [f,vertices]
  have c' : ∑ i : Fin n, f (i+1) = (vertices x).card := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f |>.trans c
  rw [two_mul,← c,show ∑ i, f i + ∑ i, f i = ∑ i, f i + ∑ i : Fin n, f (i+1) by rw [c,c'],
    ← Fin.sum_univ_eq_sum_range,← sum_add_distrib,← sum_add_distrib]
  have e (i : Fin n) : f i + f (i+1) + price tight (window x i.val) = 1 := by
    have a : idx n i.val = i := by simpa using index i 0
    have b := h i
    simp [vertices] at b
    simp [f,price,window,bit,index,a]
    cases u : x i <;> cases v : x (i+1) <;> simp_all
  simp_rw [e]
  simp
end Cycle
