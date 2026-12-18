import Paths
import QEdge
import QDiagonal
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

lemma boundStep (q : Bool) (a : ℤ) (ha : |a|≤1) (u : D → ℝ) :
    sq (step q a u) ≤ (base q*w q a)^2*sq u := by
  cases q
  · exact boundEdge a ha u
  · exact boundDiagonal a ha u

lemma normBound (q : Bool) (a : Fin m → ℤ) (ha : ∀ i, |a i|≤1) :
    sq (mass q a) ≤ 3*(base q^m*weight q a)^2 := by
  induction m with
  | zero => norm_num [sq,mass,path,weight,D,Fin.sum_univ_three]
  | succ m ih =>
    rw [recMass]
    refine (boundStep q _ (ha 0) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (fun i => a i.succ) (fun i => ha i.succ))
      (sq_nonneg _)).trans (le_of_eq ?_)
    unfold weight
    rw [Fin.prod_univ_succ (fun i => w q (a i)),pow_succ]
    ring

lemma extension (q : Bool) (a : Fin m → ℤ) (ha : ∀ i, |a i|≤1) :
    ∑ s, path q a s ≤ 3*(base q)^m*weight q a := by
  rw [peel]
  change ∑ x, mass q a x ≤ _
  have p : 0 ≤ weight q a := prod_nonneg (fun i _ => w0 q _)
  have r := base0 q
  apply le_of_sq_le_sq _ (by positivity)
  have h := normBound q a ha
  unfold sq at h
  rw [Fin.sum_univ_three] at h ⊢
  let f := mass q a
  nlinarith [sq_nonneg (f 0 - f 1),sq_nonneg (f 1 - f 2),sq_nonneg (f 2-f 0)]
end
end Lattice
