import One

namespace Runs
open Finset
noncomputable section
open scoped Classical

def exactFixed (n : ℕ) (s : Pool) := univ.filter fun σ : Equiv.Perm (Fin n) =>
  ∀ i, i.val ∈ s ↔ σ i = i

theorem exact_card (n : ℕ) (s : Pool) (hs : s ⊆ range n) :
    ((exactFixed n s).card : ℤ) = avoid (n-s.card) (n-s.card) := by
  let P := fun i : Fin n => i.val ∉ s
  let e : Subtype P ≃ ↥(range n \ s) :=
    { toFun := fun i => ⟨i.val.val,mem_sdiff.mpr ⟨mem_range.mpr i.val.isLt,i.property⟩⟩
      invFun := fun i => ⟨⟨i.val,mem_range.mp (mem_sdiff.mp i.property).1⟩,(mem_sdiff.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have c : Fintype.card (Subtype P) = n-s.card := by
    rw [Fintype.card_congr e,Fintype.card_coe,card_sdiff_of_subset hs,card_range]
  let v : derangements (Subtype P) ≃ ↥(exactFixed n s) :=
    (derangements.subtypeEquiv P).trans (Equiv.subtypeEquivRight fun σ => by
      simp only [exactFixed,mem_filter,mem_univ,true_and,P,not_not]
      rfl)
  rw [← Fintype.card_coe,Fintype.card_congr v.symm,card_derangements_eq_numDerangements,
      c,Single.a001277_diag]

def fixed (n : ℕ) := univ.filter fun σ : Equiv.Perm (Fin n) =>
  ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∀ i, a ≤ i.val ∧ i.val < b ↔ σ i = i

def blocks (n : ℕ) : ℤ := (fixed n).card

def params (n : ℕ) : Finset Position := (range n).sigma fun r => range (r+1)
def interval (n : ℕ) (p : Position) := window ⟨n-p.1,p.2⟩

theorem allowed {n : ℕ} {p : Position} (h : p ∈ params n) :
    (⟨n-p.1,p.2⟩ : Position) ∈ windows (n+1) := by
  simp only [params,windows,mem_sigma,mem_range,mem_Ico] at *
  omega

theorem fixed_count (n : ℕ) : blocks n = Single.fixedBlock n := by
  let f := fun p => exactFixed n (interval n p)
  have e : fixed n = (params n).biUnion f := by
    ext σ
    simp only [fixed,mem_filter,mem_univ,true_and,mem_biUnion,f,exactFixed]
    constructor
    · rintro ⟨a,b,h,k,t⟩
      refine ⟨⟨n-(b-a),a⟩,by simp [params]; omega,?_⟩
      simpa only [interval,window,mem_Ico,show a+(n-(n-(b-a)))=b by omega] using t
    · rintro ⟨p,hp,t⟩
      have z := within (allowed hp)
      dsimp only at z
      exact ⟨p.2,p.2+(n-p.1),by omega,by omega,by simpa [interval,window] using t⟩
  have sub (p) (hp : p ∈ params n) : interval n p ⊆ range n := valid (allowed hp)
  have g : (↑(params n) : Set Position).PairwiseDisjoint f := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro σ x y
    have eq : interval n p = interval n q := by
      ext i
      by_cases t : i < n
      · exact ((mem_filter.mp x).2 ⟨i,t⟩).trans ((mem_filter.mp y).2 ⟨i,t⟩).symm
      exact iff_of_false (fun l => t (mem_range.mp (sub p hp l))) (fun l => t (mem_range.mp (sub q hq l)))
    have z := unique (within (allowed hp)).1 (within (allowed hq)).1 eq
    obtain ⟨r,i⟩ := p
    obtain ⟨s,j⟩ := q
    simp [params] at hp hq z
    have u : r=s := by omega
    have v : i=j := by omega
    subst_vars; exact ne rfl
  rw [blocks,e,card_biUnion g,Nat.cast_sum]
  have t : (∑ p ∈ params n, ((f p).card : ℤ)) = ∑ p ∈ params n, avoid p.1 p.1 := by
    apply sum_congr rfl
    intro p hp
    have z := within (allowed hp)
    dsimp only at z
    unfold f
    rw [exact_card _ _ (sub p hp),interval,window,Nat.card_Ico,Nat.add_sub_cancel_left,
      show n-(n-p.1)=p.1 by omega]
  rw [t,params,sum_sigma]
  rfl

end
end Runs
