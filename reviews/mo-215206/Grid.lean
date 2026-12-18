import Paths
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

abbrev Col (m : ℕ) := Fin (m+1) → ℤ
abbrev Grid (m n : ℕ) := Fin (n+1) → Col m
def diff (f : Col m) (i : Fin m) := f i.succ - f i.castSucc
def Valid (f : Col m) := ∀ i, |diff f i| ≤ 1
def Near (q : Bool) (f g : Col m) :=
  (∀ i, |g i-f i| ≤ 1) ∧
  (q = true → ∀ i : Fin m, |g i.succ - f i.castSucc| ≤ 1 ∧ |g i.castSucc - f i.succ| ≤ 1)
def Good (q : Bool) (c : ℤ) (X : Grid m n) :=
  X 0 0 = c ∧ (∀ j, Valid (X j)) ∧ ∀ j : Fin n, Near q (X j.castSucc) (X j.succ)
def prev (X : Grid m (n+1)) : Grid m n := fun j => X j.castSucc
def last (X : Grid m n) := X (Fin.last n)
def offsets (X : Grid m (n+1)) (i : Fin (m+1)) : D := code (last X i - last (prev X) i)
def cost (q : Bool) (X : Grid m n) := weight q (diff (last X))
variable {q : Bool} {c : ℤ} {X : Grid m (n+1)}

lemma goodPrev (h : Good q c X) : Good q c (prev X) :=
  ⟨h.1,fun j => h.2.1 j.castSucc,fun j => h.2.2 j.castSucc⟩
lemma adjacent (h : Good q c X) : Near q (last (prev X)) (last X) :=
  h.2.2 (Fin.last n)
lemma shift (h : Good q c X) (i : Fin (m+1)) :
    val (offsets X i) = last X i - last (prev X) i :=
  decode _ ((adjacent h).1 i)

lemma identical {Y : Grid m (n+1)} (x : Good q c X) (y : Good q c Y)
    (p : prev X = prev Y) (s : offsets X = offsets Y) : X = Y := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · funext i
    change last X i = last Y i
    have a := shift x i
    rw [p,s,shift y i] at a
    omega
  · intro i; exact congrFun p i

lemma cost_path (h : Good q c X) :
    cost q X = path q (diff (last (prev X))) (offsets X) := by
  unfold cost path weight
  apply prod_congr rfl
  intro i _
  unfold cell
  rw [shift h,shift h]
  split
  · next b =>
      obtain ⟨a,z⟩ := b
      have ⟨u,v⟩ := (adjacent h).2 a i
      unfold diff at z
      rw [abs_le] at u v
      rcases z with z|z <;> apply False.elim <;> apply z.not_ge <;> rw [abs_le] <;> omega
  · congr 1
    unfold diff
    ring
end
end Lattice
