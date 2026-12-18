import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Molien
open Finset

def lift {α : Type} [DecidableEq α] (f : ℕ → Finset α) (n : ℕ) :=
  (range (n+1)).biUnion fun i => (f i).image (fun p => (n-i,p))

lemma mem_lift {α : Type} [DecidableEq α] {f : ℕ → Finset α} {g : α → ℕ}
    (h : ∀ i p, p ∈ f i ↔ g p=i) (n : ℕ) (p : ℕ × α) :
    p ∈ lift f n ↔ p.1 + g p.2 = n := by
  rcases p with ⟨a,b⟩
  simp only [lift,mem_biUnion,mem_range,mem_image,h,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,t,e,rfl,rfl⟩
    omega
  · intro z
    exact ⟨g b,by omega,b,rfl,by omega,rfl⟩

lemma count_lift {α : Type} [DecidableEq α] (f : ℕ → Finset α) (n : ℕ) :
    (lift f n).card = ∑ i ∈ range (n+1), (f i).card := by
  unfold lift
  have d : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint
      (fun i => (f i).image (fun p => (n-i,p))) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,e⟩ := mem_image.mp b
    have := congrArg Prod.fst e
    simp at this
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  rw [card_biUnion d]
  apply sum_congr rfl
  intro i _
  exact card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)

abbrev E := ℕ × ℕ × ℕ × ℕ
def total (x : E) := x.1 + (x.2.1 + (x.2.2.1 + x.2.2.2))
def pairs := lift (fun i => ({i} : Finset ℕ))
def triples := lift pairs
def stars := lift triples

lemma star_mem (n : ℕ) (x : E) : x ∈ stars n ↔ total x = n := by
  exact mem_lift (g:=fun t : ℕ × ℕ × ℕ => t.1 + (t.2.1+t.2.2))
    (fun _ _ => mem_lift (g:=fun t : ℕ × ℕ => t.1 + t.2)
      (fun _ _ => mem_lift (f:=fun i => ({i} : Finset ℕ)) (g:=id) (fun _ _ => mem_singleton) _ _) _ _) n x

lemma pair_card (n : ℕ) : (pairs n).card = n+1 := by simp [pairs,count_lift]
lemma tri_card (n : ℕ) : 2*(triples n).card = (n+1)*(n+2) := by
  simp only [triples,count_lift,pair_card]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ];linarith
lemma star_card (n : ℕ) : 6*(stars n).card = (n+1)*(n+2)*(n+3) := by
  simp only [stars,count_lift]
  induction n with
  | zero => simp [triples,count_lift,pair_card]
  | succ n ih => rw [sum_range_succ];linarith [tri_card (n+1)]
end Molien
