import Fixed

namespace Runs

theorem consecutive (i : ℕ) (l : Word) :
    bond i l ↔ ∃ u v : Word, l = u ++ i :: (i+1) :: v := by
  induction l with
  | nil =>
    simp [bond]
  | cons x l ih =>
    rw [bond,ih]
    constructor
    · rintro (⟨rfl,h⟩|⟨u,v,rfl⟩)
      · cases l with
        | nil => simp at h
        | cons y l =>
          simp at h; subst y
          exact ⟨[],l,rfl⟩
      · exact ⟨x::u,v,rfl⟩
    · rintro ⟨u,v,h⟩
      cases u with
      | nil =>
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        exact Or.inl ⟨rfl,rfl⟩
      | cons y u =>
        simp at h
        exact Or.inr ⟨u,v,h.2⟩

theorem a001277 :
    (∀ n : ℕ, 2 ≤ n → countOne n = if Even n then blocks n else blocks n - 1) ∧
    (∀ n : ℕ, 5 ≤ n → countOne n - n*countOne (n-1) + ((n:ℤ)-1)*countOne (n-3) = 0) := by
  simp_rw [single_count,fixed_count]
  exact Single.algebra

theorem a001278 (n : ℕ) (h : 6 ≤ n) :
    count n + (-(n:ℤ)-3)*count (n-1) + 3*((n:ℤ)-2)*count (n-2) +
    2*((n:ℤ)-1)*count (n-3) + (-6*(n:ℤ)+17)*count (n-4) +
    (-(n:ℤ)+5)*count (n-5) + 3*((n:ℤ)-4)*count (n-6) = 0 := by
  simp_rw [counting]
  exact Formula.algebra n h

end Runs
#print axioms Runs.consecutive
#print axioms Runs.forced_size
#print axioms Runs.fiber_size
#print axioms Runs.counting
#print axioms Runs.single_count
#print axioms Runs.fixed_count
#print axioms Runs.a001277
#print axioms Runs.a001278
