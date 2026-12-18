import Paths
namespace Below
noncomputable section

def east (e b k : ℕ) : Set (List Bool) :=
  if e = 0 then ∅ else
  if e < b then if k = 0 then ∅ else paths (e-1) b (k-1) else paths (e-1) b k

def north (e b k : ℕ) : Set (List Bool) :=
  if b = 0 then ∅ else paths e (b-1) k

theorem splitPath (e b k : ℕ) (h : 0 < e+b) :
    paths e b k = List.cons true '' east e b k ∪ List.cons false '' north e b k := by
  ext w
  cases w with
  | nil => simp [paths];omega
  | cons t w =>
    cases t
    · simp [paths,marks,north]
      by_cases a : b = 0
      · simp [a]
      simp [a, show (b:ℤ)-e-1 = ((b-1:ℕ):ℤ)-e by omega]
      omega
    · simp [paths,marks,east]
      by_cases a : e = 0
      · simp [a]
      split_ifs <;> simp [a, show (b:ℤ)-e+1 = (b:ℤ)-((e-1:ℕ):ℤ) by omega] <;> omega

theorem count (e b k : ℕ) (h : 0 < e+b) :
    A e b k =
      (if e = 0 then 0 else if e < b then if k = 0 then 0 else A (e-1) b (k-1) else A (e-1) b k)
      + (if b = 0 then 0 else A e (b-1) k) := by
  have d : Disjoint (List.cons true '' east e b k) (List.cons false '' north e b k) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
    cases e
  have fe : (east e b k).Finite := by
    unfold east
    split_ifs <;> first | exact Set.finite_empty | apply finite
  have fn : (north e b k).Finite := by
    unfold north
    split_ifs <;> first | exact Set.finite_empty | apply finite
  rw [A,splitPath _ _ _ h,Set.ncard_union_eq d (fe.image _) (fn.image _),
      Set.ncard_image_of_injective _ List.cons_injective,
      Set.ncard_image_of_injective _ List.cons_injective]
  unfold east north
  split_ifs <;> simp [A]

theorem zero (k : ℕ) : A 0 0 k = if k = 0 then 1 else 0 := by
  have z : paths 0 0 k = if k = 0 then {[]} else ∅ := by
    ext w
    cases w with
    | nil => split_ifs <;> simp_all [paths,marks]; omega
    | cons a w => cases a <;> split_ifs <;> simp [paths]
  rw [A,z]
  split_ifs <;> simp
end
end Below
