import Degree
namespace Special
open Finset
variable {n z r q k : ℕ}

lemma edgeCount (G : SimpleGraph (Fin n))
    (h : ∀ i : Fin n, z+r ≤ i.val → i.val+r < n → k * loc G i < deg G i) :
    goodCount G k ≤ z+2*r := by
  classical
  let s := univ.filter (fun i => deg G i ≤ k * loc G i)
  change s.card ≤ _
  rw [← card_image_of_injective s Fin.val_injective]
  have a : s.image Fin.val ⊆ range (z+r) ∪ Ico (n-r) n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have b := (mem_filter.mp hj).2
    rw [mem_union,mem_range,mem_Ico]
    by_cases x : z+r ≤ j.val
    · right
      have y : ¬ j.val+r < n := fun y => (h j x y).not_ge b
      omega
    · left;omega
  apply (card_le_card a).trans
  apply (card_union_le _ _).trans
  rw [card_range,Nat.card_Ico]
  omega

def size (k r : ℕ) := r*(k*r+1)+r*r

def family (k r : ℕ) := strip (size k r) (r*(k*r+1)) r (k*r+1)

theorem few (k r : ℕ) (hr : 0 < r) :
    goodCount (family k r) (k+2) ≤ r*(k*r+1)+2*r := by
  apply edgeCount
  intro i hi hj
  have b := interior r hr (Nat.succ_pos (k*r)) i hi hj
  have a : loc (family k r) i ≤ r := localBound i
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ a)
  exact lt_of_lt_of_le (by nlinarith : (k+2)*r < k*r+1+r+r) b
end Special
