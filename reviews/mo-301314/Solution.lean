import Vanish
namespace Relu
open Finset
noncomputable section
variable {m n r : ℕ}

def maxEntry [NeZero r] [NeZero n] (X : M r n) :=
  univ.sup' univ_nonempty (fun i => univ.sup' univ_nonempty (fun j => |X i j|))

theorem main [NeZero r] [NeZero n] (U : M r m) (b : V m) (hb : ∀ i, 0 ≤ b i) :
    IsGreatest {a : ℝ | ∃ X : M m n, InBox b X ∧ maxEntry (commutator U X) = a}
      (univ.sup' univ_nonempty (fun i => radius (U i) b)) := by
  have h (X : M m n) (hX : InBox b X) : maxEntry (commutator U X) ≤
      univ.sup' univ_nonempty (fun i => radius (U i) b) := by
    apply sup'_le
    intro i hi
    apply sup'_le
    intro j _
    exact ((sharp U b hb i j).2 ⟨X,hX,rfl⟩).trans (le_sup' (fun i => radius (U i) b) hi)
  constructor
  · obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' univ_nonempty (fun i => radius (U i) b)
    obtain ⟨X,hX,f⟩ := (sharp U b hb i (0 : Fin n)).1
    refine ⟨X,hX,le_antisymm (h X hX) ?_⟩
    rw [e,← f]
    exact (le_sup' (fun j => |commutator U X i j|) (mem_univ 0)).trans
      (le_sup' (fun l => univ.sup' univ_nonempty (fun j => |commutator U X l j|)) hi)
  · rintro _ ⟨X,hX,rfl⟩
    exact h X hX

theorem kernel (U : M r m) (X : M m n) :
    commutator U X = 0 ↔ ∀ i j,
      let p := side (U i) (fun l => X l j)
      let q := side (U i) (-(fun l => X l j))
      0 ≤ p ∧ 0 ≤ q ∧ (p = 0 ∨ q = 0) := by
  rw [← Matrix.ext_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [entry,value,Matrix.zero_apply,neg_eq_zero]
  dsimp
  rcases le_total (side (U i) (fun l => X l j)) (side (U i) (-(fun l => X l j))) with h|h
  · rw [min_eq_left h]
    constructor
    · intro a;exact ⟨a.ge,by linarith,.inl a⟩
    · rintro ⟨a,_,b|b⟩ <;> linarith
  · rw [min_eq_right h]
    constructor
    · intro a;exact ⟨by linarith,a.ge,.inr a⟩
    · rintro ⟨_,a,b|b⟩ <;> linarith
end
end Relu
#print axioms Relu.main
#print axioms Relu.extrema
#print axioms Relu.commute
#print axioms Relu.kernel
