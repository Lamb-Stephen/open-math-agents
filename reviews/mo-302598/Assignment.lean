import Rook
namespace Molien
open Finset
noncomputable section

def sixth (i : Fin 6) (x : E) : ℂ := if x ∈ orbit (label i) then 1/4 else 0

lemma sixth_invariant (i) : Invariant 3 (sixth i) := by
  rw [criteria]
  constructor
  · intro x hx
    exact if_neg (fun h => hx (perm (mem_filter.mp (belongs i)).1 h))
  · intro x y hy
    have e : y ∈ orbit (label i) ↔ x ∈ orbit (label i) := by
      constructor
      · intro g
        rw [← orbit_eq g,orbit_eq hy]
        exact refl _
      · intro g
        rw [← orbit_eq g]
        exact hy
    simp only [sixth,e]

lemma six_inj : Function.Injective sixth := by
  intro i j h
  have a := congrFun h (label i)
  rw [sixth,if_pos (refl _),sixth] at a
  split at a
  · next b => exact lab_inj (distinct (by decide) (belongs j) (belongs i) b (refl _))
  · norm_num at a

def assigned (f : E → ℂ) (S : Finset V) := ∃ i, f=sixth i ∧ S=tri i

theorem association :
    (∀ i, Invariant 3 (sixth i) ∧ ∃! S, Triangle S ∧ assigned (sixth i) S) ∧
    (∀ S, Triangle S → ∃! f, assigned f S) := by
  constructor
  · intro i
    refine ⟨sixth_invariant i,tri i,⟨(rook _).mpr ⟨i,rfl⟩,i,rfl,rfl⟩,?_⟩
    rintro S ⟨_,j,g,rfl⟩
    rw [six_inj g]
  · intro S h
    obtain ⟨i,rfl⟩ := (rook S).mp h
    refine ⟨sixth i,⟨i,rfl,rfl⟩,?_⟩
    rintro f ⟨j,rfl,e⟩
    rw [tri_inj e]

theorem decomposition (f : E → ℂ) (h : Invariant 3 f) (x : E) :
    f x = ∑ i : Fin 6, 4*f (label i)*sixth i x := by
  obtain ⟨a,b⟩ := (criteria _ _).mp h
  by_cases g : x ∈ permitted 3
  · obtain ⟨y,hy,v⟩ := exists_pick (by decide : 3%2=1) g
    rw [← labels] at hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [sum_eq_single i]
    · rw [sixth,if_pos v,b _ _ v];ring
    · intro j _ ne
      rw [sixth,if_neg (fun z => ne (lab_inj (distinct (by decide) (belongs i) (belongs j) v z))),mul_zero]
    · simp
  · rw [a x g]
    symm
    apply sum_eq_zero
    intro i _
    rw [sixth,if_neg (fun z => g (perm (mem_filter.mp (belongs i)).1 z)),mul_zero]
end
end Molien
