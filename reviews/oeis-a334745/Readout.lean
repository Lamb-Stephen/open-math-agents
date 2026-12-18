import Bands
import Mathlib.Data.Nat.Choose.Basic

namespace Coil

theorem pascal (f : ℕ → ℤ → ℕ) (h : ∀ j, f 0 j = if j = 0 then 1 else 0)
    (g : ∀ r j, f (r+1) j = f r (j-1) + f r j) (r : ℕ) :
    (∀ j : ℤ, j < 0 → f r j = 0) ∧ ∀ j : ℕ, f r j = r.choose j := by
  induction r with
  | zero =>
    constructor
    · intro j hj; rw [h,if_neg (by omega)]
    · intro j; cases j <;> simp [h]; omega
  | succ r ih =>
    constructor
    · intro j hj
      rw [g,ih.1 _ (by omega),ih.1 _ hj,add_zero]
    · intro j
      rw [g]
      cases j with
      | zero => rw [ih.1 _ (by omega),ih.2]; simp
      | succ j =>
        rw [show ((j+1:ℕ):ℤ)-1=j by omega,ih.2,ih.2,Nat.choose_succ_succ]

theorem chooseL (r j : ℕ) : leftE r j = r.choose j := by
  refine (pascal leftE ?_ sumL r).2 j
  intro i
  simp [leftE,mass,tile,stage,center]
  split_ifs <;> omega

theorem chooseR (r j : ℕ) : rightE r j = r.choose j := by
  refine (pascal rightE ?_ sumR r).2 j
  intro i
  simp [rightE,mass,tile,stage,center]
  split_ifs <;> omega

/-- Red sector in the source diagram. Read the horizontal top edge from left
to right, then descend the upper-right edge. Positions use zero-based j. -/
def red (n j : ℕ) : Pt :=
  let r : ℤ := ↑(n/2)
  let h : ℤ := ↑(n%2)
  let k : ℤ := j
  if k < r+h then (4*k-2*r,6*r+4*h)
  else (2*k,6*(2*r-k)+4*h)

def row (n j : ℕ) := tile n (red n j)

theorem evenL (r j : ℕ) (h : j < r) : row (2*r) j = r.choose j := by
  rw [← chooseL,row,leftE,mass]
  congr 1
  unfold red
  dsimp only
  rw [if_pos (by omega)]
  apply Prod.ext <;> simp only [center] <;> omega

theorem evenR (r j : ℕ) (h : r ≤ j) : row (2*r) j = r.choose (j-r) := by
  rw [← chooseR,row,rightE,mass]
  congr 1
  unfold red
  dsimp only
  rw [if_neg (by omega)]
  apply Prod.ext <;> simp only [center] <;> omega

theorem oddL (r j : ℕ) (h : j ≤ r) : row (2*r+1) j = r.choose j := by
  rw [← chooseL,← copyL,row,leftO,mass]
  congr 1
  unfold red
  dsimp only
  rw [if_pos (by omega)]
  apply Prod.ext <;> simp only [center] <;> omega

theorem oddR (r j : ℕ) (h : r < j) : row (2*r+1) j = (r+1).choose (j-r) := by
  rw [← chooseR,copyR,row,rightO,mass]
  congr 1
  unfold red
  dsimp only
  rw [if_neg (by omega)]
  apply Prod.ext <;> simp only [center] <;> omega

end Coil

