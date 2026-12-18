import Alignment
import AllTiles
import Vertices

namespace Coil

theorem rowwise (r j : ℕ) (h : j < r+1) :
    a (2*(tri r+j)+1) = row (r+1) j := by
  obtain ⟨m,e⟩ : ∃ m, r = 2*m ∨ r = 2*m+1 := ⟨r/2,by omega⟩
  rcases e with rfl|rfl
  · exact odd_row m j h
  · rw [show 2*m+1+1=2*(m+1) by omega]
    exact even_row m j (by omega)

theorem enough (n : ℕ) : ∃ k, n ≤ tri k := by
  use 2*n
  unfold tri
  have u : 2*n ≤ 2*n*(2*n+1) := by nlinarith
  omega

def rowId (n : ℕ) := Nat.find (enough n)

/-- Flatten the highlighted sectors in order, starting at index 1. -/
def b (n : ℕ) := row (rowId n) (n-1-tri (rowId n-1))

theorem main (n : ℕ) (h : 1 ≤ n) : a (2*n-1) = b n := by
  have u : n ≤ tri (rowId n) := Nat.find_spec (enough n)
  have l : ∀ m < rowId n, ¬ n ≤ tri m := fun _ g => Nat.find_min (enough n) g
  unfold b
  cases e : rowId n with
  | zero =>
    rw [e] at u
    change n ≤ 0 at u
    omega
  | succ r =>
    rw [e] at u l
    have t := l r (by omega)
    have inc : tri (r+1) = tri r + (r+1) := by
      unfold tri
      rw [show (r+1)*(r+1+1) = r*(r+1)+2*(r+1) by ring]
      omega
    rw [Nat.add_sub_cancel,← rowwise r _ (by omega)]
    congr 1
    omega

end Coil

#print axioms Coil.bij
#print axioms Coil.inward
#print axioms Coil.equilateral
#print axioms Coil.reflection
#print axioms Coil.covers
#print axioms Coil.positive
#print axioms Coil.rowwise
#print axioms Coil.main
