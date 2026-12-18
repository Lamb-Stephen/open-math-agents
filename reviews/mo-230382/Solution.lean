import AllCases

namespace Split
theorem main (N r : ℕ) (hn : 3≤N) (hr : 1≤r) (_hi : r≤N) :
    IsGreatest {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧
      x = m₀.choose j * m₁.choose (r - j)} (answer N r) := by
  constructor
  · unfold answer
    split
    · exact ⟨1,N-1,0,by omega,by omega,by omega,by omega,by simp⟩
    split
    · exact ⟨1,N-1,1,by omega,by omega,by omega,by omega,by simp⟩
    · exact ⟨2,N-2,1,by omega,by omega,by omega,by omega,by rw [show Nat.choose 2 1=2 by decide]⟩
  · rintro x ⟨m,n,j,h,g,e,b,rfl⟩
    have := upper h g j (r-j)
    rwa [e, Nat.add_sub_of_le b] at this

theorem two (r : ℕ) (hr : 1≤r) (hi : r≤2) :
    IsGreatest {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = 2 ∧ j ≤ r ∧
      x = m₀.choose j * m₁.choose (r - j)} 1 := by
  constructor
  · refine ⟨1,1,1,by decide,by decide,by decide,hr,?_⟩
    rcases (by omega : r=1 ∨ r=2) with rfl|rfl <;> decide
  · rintro x ⟨m,n,j,h,g,e,b,rfl⟩
    rw [show m=1 by omega,show n=1 by omega]
    rcases (by omega : r=1 ∨ r=2) with rfl|rfl <;>
      rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl <;> decide
end Split
#print axioms Split.main
#print axioms Split.two
