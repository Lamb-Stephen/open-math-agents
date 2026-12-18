import Chain
namespace Closing
open Matrix
variable {n m : ℕ}

def allowed (S : Set (V n)) (w : V n) : Prop :=
  S = ∅ ∨ w = 0 ∨ ∃ v ∈ S,
    (∀ u ∈ S, ∃ r : ℝ, 0 < r ∧ u = r • v) ∧ ∃ t : ℝ, 0 ≤ t ∧ w = t • v

theorem classify (S : Set (V n)) (h : ∀ v ∈ S, v ≠ 0) (w : V n) :
    fits S w ↔ allowed S w := by
  constructor
  · intro f
    by_cases a : S = ∅
    · exact .inl a
    by_cases b : w = 0
    · exact .inr (.inl b)
    have d : ∀ v ∈ S, ∃ t : ℝ, 0 < t ∧ w = t • v := by
      intro v hv
      obtain ⟨t,ht,e⟩ := ((ray v w).mp (f v hv)).resolve_left (h v hv)
      refine ⟨t,lt_of_le_of_ne ht ?_,e⟩
      intro z
      exact b (by simpa [← z] using e)
    obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr a
    obtain ⟨t,ht,e⟩ := d v hv
    refine .inr (.inr ⟨v,hv,?_,t,ht.le,e⟩)
    intro u hu
    obtain ⟨s,hs,g⟩ := d u hu
    refine ⟨s⁻¹*t,by positivity,?_⟩
    rw [mul_smul,← e,g,inv_smul_smul₀ hs.ne']
  · rintro (rfl|rfl|⟨v,hv,p,t,ht,rfl⟩) u hu
    · contradiction
    · exact (ray _ _).mpr (.inr ⟨0,le_rfl,by simp⟩)
    · obtain ⟨s,hs,rfl⟩ := p u hu
      exact (ray _ _).mpr (.inr ⟨t/s,by positivity,by rw [smul_smul,div_mul_cancel₀ _ hs.ne']⟩)

theorem main (t : Chain n m) (C : M m n) :
    works t C ↔ ∀ i, allowed (marks t i) (C i) := by
  rw [factor]
  exact forall_congr' (fun i => classify _ (nz t i) _)

theorem one (W : M n m) (C : M m n) :
    (∀ d : V m, (∀ j, 0 < d j) → ∀ x : V n,
      0 ≤ x ⬝ᵥ ((W * diagonal d * C) *ᵥ x)) ↔
    ∀ i, (fun j => W j i) = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ C i = t • (fun j => W j i) := by
  exact (separate W C).trans (forall_congr' (fun i => ray _ _))

noncomputable def exampleW : M 2 1 := Matrix.of fun _ _ => 1

theorem transpose_fails :
    ¬ works ((Chain.start (1 : M 2 2)).step exampleW) exampleWᵀ := by
  intro h
  have f := (factor _ _).mp h 0
  let v : V 2 := fun j => (1 : M 2 2) j 0
  have z : v ≠ 0 := by
    intro e
    have u := congrFun e 0
    norm_num [v] at u
  have k : v ∈ marks ((Chain.start (1 : M 2 2)).step exampleW) 0 :=
    ⟨0,.inl ⟨by simp [exampleW],rfl,z⟩⟩
  obtain ⟨r,_,hr⟩ := ((ray _ _).mp (f v k)).resolve_left z
  have u := congrFun hr 1
  norm_num [v,exampleW,Matrix.one_apply] at u
end Closing
#print axioms Closing.main
#print axioms Closing.one
#print axioms Closing.transpose_fails
