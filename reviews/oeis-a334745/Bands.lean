import Inward

namespace Coil

def leftE (r : ℕ) (j : ℤ) := mass (2*r) r (-j) (j-r)
def leftO (r : ℕ) (j : ℤ) := mass (2*r+1) (r+1) (-j) (j-r)
def rightE (r : ℕ) (j : ℤ) := mass (2*r) (r-j) (-↑r) j
def rightO (r : ℕ) (j : ℤ) := mass (2*r+1) (r+1-j) (-↑r) j

theorem even_growth (r : ℕ) (a b c : ℤ) (h : a+b+c = 0)
    (v : 2*r+1 < a.natAbs+b.natAbs+c.natAbs) :
    mass (2*(r+1)) a b c = mass (2*r+1) (a+1) b c +
      mass (2*r+1) a (b+1) c + mass (2*r+1) a b (c+1) := by
  rw [show 2*(r+1)=2*r+1+1 by omega,advance _ _ _ _ (Or.inl h) v,
      show sgn (2*r+1) = -1 by unfold sgn; split <;> omega]
  simp

theorem odd_growth (r : ℕ) (a b c : ℤ) (h : a+b+c = 1)
    (v : 2*r < a.natAbs+b.natAbs+c.natAbs) :
    mass (2*r+1) a b c = mass (2*r) (a-1) b c +
      mass (2*r) a (b-1) c + mass (2*r) a b (c-1) := by
  rw [advance _ _ _ _ (Or.inr h) v,show sgn (2*r) = 1 by unfold sgn; split <;> omega]

theorem copyL (r : ℕ) (j : ℤ) : leftO r j = leftE r j := by
  unfold leftO leftE
  rw [odd_growth _ _ _ _ (by omega) (by omega),
    outside _ _ (-j-1) _ (by omega) (by omega),
    outside _ _ _ (j-r-1) (by omega) (by omega)]
  simp

theorem sumL (r : ℕ) (j : ℤ) : leftE (r+1) j = leftE r (j-1) + leftE r j := by
  rw [← copyL r (j-1),← copyL r j]
  unfold leftE leftO
  rw [even_growth _ _ _ _ (by omega) (by omega),
    outside _ _ _ _ (by omega) (by omega),zero_add]
  push_cast
  congr 2 <;> omega

theorem copyR (r : ℕ) (j : ℤ) : rightE (r+1) j = rightO r j := by
  unfold rightE rightO
  rw [even_growth _ _ _ _ (by omega) (by omega),
    outside _ _ _ _ (by omega) (by omega),zero_add,
    outside _ _ _ (j+1) (by omega) (by omega),add_zero]
  push_cast
  congr 1; omega

theorem sumR (r : ℕ) (j : ℤ) : rightE (r+1) j = rightE r (j-1) + rightE r j := by
  rw [copyR]
  unfold rightO rightE
  rw [odd_growth _ _ _ _ (by omega) (by omega),
    outside _ _ (-↑r-1) _ (by omega) (by omega),add_zero,add_comm]
  congr 2 <;> omega

end Coil

