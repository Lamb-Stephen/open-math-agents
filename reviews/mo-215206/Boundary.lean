import Grid
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

def startCode (X : Grid m 0) (i : Fin m) := code (diff (last X) i)
lemma initial_inj {q : Bool} {c : ℤ} {X Y : Grid m 0} (x : Good q c X)
    (y : Good q c Y) (h : startCode X = startCode Y) : X = Y := by
  funext j
  have r : j = 0 := by omega
  subst j
  funext i
  refine Fin.induction (x.1.trans y.1.symm) ?_ i
  intro a ih
  have p : diff (X 0) a = diff (Y 0) a := by
    have v : code (diff (X 0) a) = code (diff (Y 0) a) := congrFun h a
    exact (decode _ (x.2.1 0 a)).symm.trans ((congrArg val v).trans (decode _ (y.2.1 0 a)))
  unfold diff at p
  omega

lemma initial_bound (q : Bool) (c : ℤ) (S : Finset (Grid m 0))
    (h : ∀ X ∈ S, Good q c X) : ∑ X ∈ S, cost q X ≤ (2+factor q)^m := by
  let f (s : Fin m → D) := ∏ i, w q (val (s i))
  have e : (∑ X ∈ S, cost q X) = ∑ s ∈ S.image startCode, f s := by
    rw [sum_image (fun X hx Y hy => initial_inj (h X hx) (h Y hy))]
    apply sum_congr rfl
    intro X hx
    unfold cost weight f startCode
    apply prod_congr rfl
    intro i _
    exact congrArg (w q) (decode _ ((h X hx).2.1 (Fin.last 0) i)).symm
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ =>
    show 0 ≤ f s from prod_nonneg (fun i _ => w0 _ _))).trans ?_
  unfold f
  rw [← Fintype.prod_sum (fun (_ : Fin m) (j : D) => w q (val j))]
  have v : (∑ j : D, w q (val j)) = 2 + factor q := by
    norm_num [D,Fin.sum_univ_three,w,val]
    ring
  simp [v]
end
end Lattice
