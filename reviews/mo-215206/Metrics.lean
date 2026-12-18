import Rectangle
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

def Euclidean (c : ℤ) (X : Grid m n) : Prop :=
  X 0 0 = c ∧ ∀ j k i l, (X j i-X k l)^2 ≤
    ((j.val:ℤ)-k.val)^2 + ((i.val:ℤ)-l.val)^2
def Manhattan (c : ℤ) (X : Grid m n) : Prop :=
  X 0 0 = c ∧ ∀ j k i l, |X j i-X k l| ≤
    |(j.val:ℤ)-k.val| + |(i.val:ℤ)-l.val|

lemma integral {x : ℤ} (h : x^2 ≤ 2) : |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra! b
    have : x ≤ -2 := by omega
    nlinarith
  · by_contra! b
    have : 2 ≤ x := by omega
    nlinarith

lemma euclidean_good {c : ℤ} {X : Grid m n} (h : Euclidean c X) : Good true c X := by
  refine ⟨h.1,?_,?_⟩
  · intro j i
    apply integral
    refine (h.2 j j i.succ i.castSucc).trans ?_
    simp
  intro j
  constructor
  · intro i
    apply integral
    refine (h.2 j.succ j.castSucc i i).trans ?_
    simp
  · intro _ i
    constructor
    · apply integral
      refine (h.2 j.succ j.castSucc i.succ i.castSucc).trans ?_
      simp <;> norm_num
    · apply integral
      refine (h.2 j.succ j.castSucc i.castSucc i.succ).trans ?_
      simp <;> norm_num

lemma manhattan_good {c : ℤ} {X : Grid m n} (h : Manhattan c X) : Good false c X := by
  refine ⟨h.1,?_,?_⟩
  · intro j i
    simpa [diff] using h.2 j j i.succ i.castSucc
  intro j
  refine ⟨?_,by simp⟩
  intro i
  simpa using h.2 j.succ j.castSucc i i
end
end Lattice
