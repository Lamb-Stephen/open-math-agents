import Space
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
namespace Molien
open Finset
abbrev V := Fin 3 × Fin 3
def adjacent (a b : V) := a ≠ b ∧ (a.1=b.1 ∨ a.2=b.2)
instance (a b) : Decidable (adjacent a b) := by unfold adjacent;infer_instance

def row (i : Fin 3) : Finset V := {(i,0),(i,1),(i,2)}
def col (i : Fin 3) : Finset V := {(0,i),(1,i),(2,i)}
def tri : Fin 6 → Finset V
| 0 => row 0
| 1 => col 1
| 2 => row 1
| 3 => row 2
| 4 => col 2
| 5 => col 0

-- In the order of the six degree-six orbit sums in the question.
def label : Fin 6 → E
| 0 => (0,2,2,2)
| 1 => (2,0,4,0)
| 2 => (6,0,0,0)
| 3 => (3,1,1,1)
| 4 => (2,0,0,4)
| 5 => (2,4,0,0)

lemma belongs (i : Fin 6) : label i ∈ reps 3 := by
  rw [reps,mem_filter,perm_mem]
  fin_cases i <;> decide

lemma lab_inj : Function.Injective label := by
  have h : ∀ i j : Fin 6, label i=label j → i=j := by decide
  exact fun _ _ => h _ _

lemma labels : univ.image label = reps 3 := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact belongs i
  · rw [card_image_of_injective _ lab_inj,card_univ,Fintype.card_fin]
    have := number (n:=3) (by decide)
    omega

def Triangle (S : Finset V) := ∃ a b c : V, adjacent a b ∧ adjacent b c ∧ adjacent c a ∧ S={a,b,c}
instance (S : Finset V) : Decidable (Triangle S) := by unfold Triangle;infer_instance

lemma tri_inj : Function.Injective tri := by
  have h : ∀ i j : Fin 6, tri i=tri j → i=j := by decide
  exact fun _ _ => h _ _

set_option maxHeartbeats 1000000 in
lemma rook (S : Finset V) : Triangle S ↔ ∃ i, S=tri i := by
  have a : ∀ i, Triangle (tri i) := by decide
  have b : ∀ x y z : V, adjacent x y → adjacent y z → adjacent z x →
      ∃ i, ({x,y,z} : Finset V)=tri i := by decide
  constructor
  · rintro ⟨x,y,z,h,g,k,rfl⟩
    exact b x y z h g k
  · rintro ⟨i,rfl⟩
    exact a i
end Molien
