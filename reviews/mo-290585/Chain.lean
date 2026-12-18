import Signs
namespace Closing
open Matrix
variable {n m l : ℕ}

inductive Chain (n : ℕ) : ℕ → Type
| start {m : ℕ} (U : M n m) : Chain n m
| step {m l : ℕ} (t : Chain n m) (W : M m l) : Chain n l

def products : {m : ℕ} → Chain n m → Set (M n m)
| _, .start U => {U}
| _, .step t W => {B | ∃ A ∈ products t, ∃ d : V _, (∀ i, 0 < d i) ∧ B = A * diagonal d * W}

def marks : {m : ℕ} → Chain n m → Fin m → Set (V n)
| _, .start U => fun i => {v | v = (fun j => U j i) ∧ v ≠ 0}
| _, .step t W => fun i => collect (marks t) (fun j => W j i)

theorem nz (t : Chain n m) (i : Fin m) (v : V n) (h : v ∈ marks t i) : v ≠ 0 := by
  induction t generalizing v with
  | start U => exact h.2
  | step t W ih =>
    rcases h with ⟨j,⟨_,e⟩|⟨_,e⟩⟩
    · exact ih j _ e
    · intro hv
      subst v
      rw [neg_zero] at e
      exact ih j _ e rfl

def works (t : Chain n m) (C : M m n) := ∀ A ∈ products t, safe A C

theorem factor (t : Chain n m) (C : M m n) :
    works t C ↔ ∀ i, fits (marks t i) (C i) := by
  induction t with
  | start U =>
    simp only [works, products,Set.mem_singleton_iff,forall_eq,separate,marks]
    constructor
    · intro h i v hv
      rw [hv.1]
      exact h i
    · intro h i
      by_cases z : (fun j => U j i) = 0
      · exact (ray _ _).mpr (.inl z)
      exact h i _ ⟨rfl,z⟩
  | step t W ih =>
    simp only [marks,collected]
    have e (i) : (∀ j, fits (marks t j) (W j i • C i)) ↔
        works t (outer (fun j => W j i) (C i)) := (ih _).symm
    simp_rw [e]
    constructor
    · intro h i A ha d hd
      rw [← outer_test]
      exact (separate _ _).mp (h _ ⟨A,ha,d,hd,rfl⟩) i
    · rintro h _ ⟨A,ha,d,hd,rfl⟩
      apply (separate _ _).mpr
      intro i
      exact (outer_test (A*diagonal d) (fun j => W j i) (C i)).mpr (h i A ha d hd)
end Closing
