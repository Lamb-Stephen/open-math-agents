import Cliques
open SimpleGraph Finset
namespace Special
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))

def later (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => G.Adj i j ∧ e.symm i < e.symm j)

def earlier (j : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => G.Adj i j ∧ e.symm i < e.symm j)

lemma out {i j : Fin n} : j ∈ later G e i ↔ G.Adj i j ∧ e.symm i < e.symm j := by
  classical
  simp [later]

lemma inc {i j : Fin n} : i ∈ earlier G e j ↔ j ∈ later G e i := by
  classical
  simp [earlier,later]

lemma splitDeg (i : Fin n) :
    deg G i = (later G e i).card + (earlier G e i).card := by
  have z : G.neighborSet i = ↑(later G e i ∪ earlier G e i) := by
    ext j
    rw [mem_neighborSet,mem_coe,mem_union,inc,out,out]
    constructor
    · intro a
      rcases lt_or_gt_of_ne (e.symm.injective.ne a.ne) with h|h
      · exact .inl ⟨a,h⟩
      · exact .inr ⟨a.symm,h⟩
    · rintro (⟨a,_⟩|⟨a,_⟩)
      · exact a
      · exact a.symm
  unfold deg
  rw [z,Set.ncard_coe_finset,card_union_of_disjoint]
  exact disjoint_left.mpr fun j h g =>
    (not_lt_of_ge ((out _ _).mp h).2.le) ((out _ _).mp ((inc _ _).mp g)).2

def perfect := ∀ i j k, i < j → i < k → j ≠ k →
    G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k)

lemma source (h : perfect G e) (i : Fin n) :
    ∀ j ∈ insert i (later G e i), (later G e i).card ≤ loc G j := by
  have c : G.IsClique (↑(insert i (later G e i) : Finset _) : Set (Fin n)) := by
    rw [coe_insert]
    apply IsClique.insert
    · intro j a k b g
      obtain ⟨u,v⟩ := (out G e).mp a
      obtain ⟨w,x⟩ := (out G e).mp b
      simpa using h _ _ _ v x (e.symm.injective.ne g) (by simpa) (by simpa)
    · exact fun j hj _ => ((out G e).mp hj).1
  intro j hj
  have u := below c j hj
  rw [card_insert_of_notMem (show i ∉ later G e i by simp [out])] at u
  omega
end
end Special
