import Metrics
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

def trans (X : Grid m n) : Grid n m := fun i j => X j i

theorem both (q : Bool) (c : ℤ) (S : Set (Grid m n))
    (h : ∀ X ∈ S, Good q c X) (ht : ∀ X ∈ S, Good q c (trans X)) :
    S.Finite ∧ (S.ncard : ℝ) ≤
    (base q)^(m*n)*min ((2+factor q)^m*3^n) ((2+factor q)^n*3^m) := by
  obtain ⟨fin,a⟩ := sets q c S h
  have j : Set.InjOn trans S := fun x _ y _ e => congrArg trans e
  have b := (sets q c (trans '' S) (by rintro _ ⟨x,hx,rfl⟩; exact ht x hx)).2
  rw [j.ncard_image] at b
  unfold limit at a b
  rw [mul_pow,← pow_mul] at a b
  rw [Nat.mul_comm n m] at b
  refine ⟨fin,?_⟩
  rcases le_total ((2+factor q)^m*3^n) ((2+factor q)^n*3^m) with u|u
  · rw [min_eq_left u]
    exact a.trans_eq (by ring)
  · rw [min_eq_right u]
    exact b.trans_eq (by ring)

theorem main (m n : ℕ) (c : ℤ) :
    let E := {X : Grid m n | Euclidean c X}
    let L := {X : Grid m n | Manhattan c X}
    (E.Finite ∧ (E.ncard:ℝ) ≤ (219/100:ℝ)^(m*n)*
      min ((319/100:ℝ)^m*3^n) ((319/100:ℝ)^n*3^m)) ∧
    (L.Finite ∧ (L.ncard:ℝ) ≤ (463/200:ℝ)^(m*n)*
      min ((769/250:ℝ)^m*3^n) ((769/250:ℝ)^n*3^m)) := by
  intro E L
  have e := both true c E (fun _ h => euclidean_good h) (by
    intro X hx
    change Euclidean c X at hx
    apply euclidean_good
    exact ⟨hx.1,fun j k i l => (hx.2 i l j k).trans_eq (add_comm _ _)⟩)
  have t := both false c L (fun _ h => manhattan_good h) (by
    intro X hx
    change Manhattan c X at hx
    apply manhattan_good
    exact ⟨hx.1,fun j k i l => (hx.2 i l j k).trans_eq (add_comm _ _)⟩)
  norm_num [base,factor] at e t ⊢
  exact ⟨e,t⟩

#print axioms main
#print axioms rectangles
#print axioms extension
end
end Lattice
