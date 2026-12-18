import Stars
namespace Molien
open Finset
def same (x : E) : Prop :=
  x.1%2=x.2.1%2 ∧ x.1%2=x.2.2.1%2 ∧ x.1%2=x.2.2.2%2
instance (x) : Decidable (same x) := by unfold same;infer_instance

def permitted (n : ℕ) := (stars (2*n)).filter same

lemma perm_mem {x n} : x ∈ permitted n ↔ total x=2*n ∧ same x := by
  rw [permitted,mem_filter,star_mem]

def double (i : ℕ) (x : E) : E :=
  (2*x.1+i,2*x.2.1+i,2*x.2.2.1+i,2*x.2.2.2+i)
def half (x : E) : E := (x.1/2,x.2.1/2,x.2.2.1/2,x.2.2.2/2)

lemma partition (n : ℕ) :
    permitted (n+2) = (stars (n+2)).image (double 0) ∪ (stars n).image (double 1) := by
  ext x
  rw [perm_mem,mem_union,mem_image,mem_image]
  simp only [star_mem,same,total]
  constructor
  · intro h
    by_cases z : x.1%2=0
    · left;refine ⟨half x,?_,?_⟩
      · simp only [half];omega
      · rcases x with ⟨a,b,c,d⟩;simp only [double,half,Prod.mk.injEq] at *;omega
    · right;refine ⟨half x,?_,?_⟩
      · simp only [half];omega
      · rcases x with ⟨a,b,c,d⟩;simp only [double,half,Prod.mk.injEq] at *;omega
  · rintro (⟨y,h,rfl⟩|⟨y,h,rfl⟩) <;> simp only [double] <;> omega

lemma inj (i : ℕ) : Function.Injective (double i) := by
  rintro ⟨a,b,c,d⟩ ⟨p,q,r,s⟩ h
  simp only [double,Prod.mk.injEq] at *
  omega

theorem count (n : ℕ) (hn : 1 ≤ n) :
    3*(permitted n).card = (n+1)*((n+1)^2+2) := by
  match n with
  | 0 => omega
  | 1 => decide
  | n+2 =>
    have h : Disjoint ((stars (n+2)).image (double 0)) ((stars n).image (double 1)) := by
      apply disjoint_left.mpr
      intro x a b
      obtain ⟨y,_,rfl⟩ := mem_image.mp a
      obtain ⟨z,_,e⟩ := mem_image.mp b
      have u := congrArg Prod.fst e
      simp only [double] at u
      omega
    rw [partition,card_union_of_disjoint h,card_image_of_injective _ (inj 0),card_image_of_injective _ (inj 1)]
    linarith [star_card (n+2),star_card n]
end Molien
