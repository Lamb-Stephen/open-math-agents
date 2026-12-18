import Sector

namespace Coil

theorem occupied (n : ℕ) (p : Pt) (k : ℕ) (h : k ≤ n) (z : tile k p ≠ 0) :
    (stage n).used p := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    simpa [stage] using (show p = (0,0) by simpa [tile,stage] using z)
  | succ n ih =>
    change ((stage n).used p || grow n (stage n) p != 0) = true
    rw [Bool.or_eq_true_iff]
    by_cases e : k ≤ n
    · exact Or.inl (ih e)
    have : k = n+1 := by omega
    subst k
    right
    change grow n (stage n) p ≠ 0 at z
    simpa using z

theorem first_time (n : ℕ) (p : Pt) (h : tile n p ≠ 0) (k : ℕ) (u : tile k p ≠ 0) :
    n ≤ k := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra e
    have b := occupied n p k (by omega) u
    change grow n (stage n) p ≠ 0 at h
    rw [grow,if_pos b] at h
    contradiction

theorem covers (n : ℕ) (p : Pt) (hn : 0 < n) (hp : tile n p ≠ 0) :
    ∃ a b c : ℤ, p = center a b c ∧ ∃ j < n, tile n p = row n j ∧
      (center a b c = red n j ∨ center b c a = red n j ∨ center c a b = red n j) := by
  obtain ⟨a,b,c,rfl,e,v⟩ := support n p hp
  let k := a.natAbs+b.natAbs+c.natAbs
  have t : a+b+c = ↑(k%2) := by unfold k; omega
  have m : mass k a b c ≠ 0 := by
    by_cases z : k = 0
    · unfold k at z
      have u : a = 0 := by omega
      have w : b = 0 := by omega
      have f : c = 0 := by omega
      subst a b c
      change mass 0 0 0 0 ≠ 0
      decide
    obtain ⟨j,l,g,_⟩ := reached k a b c t rfl (by omega)
    rw [g]; exact Nat.ne_of_gt (positive k j l)
  have lower := first_time _ _ hp k m
  exact ⟨a,b,c,rfl,reached _ _ _ _ e (le_antisymm lower v) hn⟩

theorem red_injective (n : ℕ) : Function.Injective (red n) := by
  intro i j h
  unfold red at h
  dsimp only at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

end Coil
