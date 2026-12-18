import Steps
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

def path (q : Bool) (a : Fin m → ℤ) (s : Fin (m+1) → D) :=
  ∏ i, cell q (a i) (s i.castSucc) (s i.succ)
def mass (q : Bool) (a : Fin m → ℤ) (x : D) :=
  ∑ s : Fin m → D, path q a (Fin.cons x s)
def weight (q : Bool) (a : Fin m → ℤ) := ∏ i, w q (a i)

lemma peel (F : (Fin (m+1) → D) → ℝ) :
    (∑ s, F s) = ∑ x : D, ∑ t : Fin m → D, F (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type' (fun (x : D) (t : Fin m → D) => F (Fin.cons x t))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => D)) _ _ (fun _ => rfl)).symm

lemma recMass (q : Bool) (a : Fin (m+1) → ℤ) :
    mass q a = step q (a 0) (mass q (fun i : Fin m => a i.succ)) := by
  funext x
  unfold mass step
  rw [peel]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  unfold path
  rw [Fin.prod_univ_succ]
  simp [Fin.castSucc_succ]
end
end Lattice
