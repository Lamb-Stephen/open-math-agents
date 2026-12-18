import Patterns
namespace Covers
noncomputable section
open scoped Classical
variable {A B : Type} {m : ℕ}


def Loose (s : Board (Option A) B m) :=
  (∀ x ∈ s, Hit x) ∧
  (∀ i : A, ∃ x ∈ s, x.1 (some i) = true) ∧
  (∀ i j : A, (∀ x ∈ s, x.1 (some i) = x.1 (some j)) → i = j)

def Copy (s : Board (Option A) B m) (a : Option A) :=
  ∀ x ∈ s, x.1 none = a.elim false (fun i => x.1 (some i))

theorem loose_iff (s : Board (Option A) B m) : Valid (s.map shift) ↔ Loose s := by
  simp only [Valid,all_map,ex_map,hit_shift]
  rfl

theorem classify (s : Board (Option A) B m) :
    Valid s ↔ Loose s ∧ ¬ ∃ a, Copy s a := by
  constructor
  · rintro ⟨h,p,q⟩
    refine ⟨⟨h,fun i => p (some i),fun i j e => Option.some.inj (q _ _ e)⟩,?_⟩
    rintro ⟨_|a,c⟩
    · obtain ⟨x,hx,h'⟩ := p none
      exact Bool.noConfusion (h'.symm.trans (c x hx))
    · have z := q none (some a) c; cases z
  · rintro ⟨⟨h,p,q⟩,g⟩
    refine ⟨h,?_,?_⟩
    · rintro (_|i)
      · by_contra! no
        exact g ⟨none,fun x hx => by simpa using no x hx⟩
      exact p i
    · rintro (_|i) (_|j) e
      · rfl
      · exact (g ⟨some j,e⟩).elim
      · exact (g ⟨some i,fun x hx => (e x hx).symm⟩).elim
      exact congrArg some (q i j e)

theorem unique {s : Board (Option A) B m} (h : Loose s)
    {a b : Option A} (u : Copy s a) (v : Copy s b) : a = b := by
  cases a <;> cases b
  · rfl
  · rename_i i
    obtain ⟨x,hx,e⟩ := h.2.1 i
    exact Bool.noConfusion (((u x hx).symm.trans (v x hx)).trans e)
  · rename_i i
    obtain ⟨x,hx,e⟩ := h.2.1 i
    exact Bool.noConfusion (((v x hx).symm.trans (u x hx)).trans e)
  · exact congrArg some (h.2.2 _ _ fun x hx => (u x hx).symm.trans (v x hx))
end
end Covers
