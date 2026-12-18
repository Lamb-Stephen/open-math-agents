import Readout

namespace Coil

theorem positive (n j : ℕ) (h : j < n) : 0 < row n j := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · rw [e]
    by_cases f : j < n/2
    · rw [evenL _ _ f]; exact Nat.choose_pos (by omega)
    · rw [evenR _ _ (by omega)]; exact Nat.choose_pos (by omega)
  · rw [e]
    by_cases f : j ≤ n/2
    · rw [oddL _ _ f]; exact Nat.choose_pos f
    · rw [oddR _ _ (by omega)]; exact Nat.choose_pos (by omega)

theorem cyclic (n : ℕ) (a b c : ℤ) (e : a+b+c = ↑(n%2))
    (v : n ≤ a.natAbs+b.natAbs+c.natAbs) :
    mass n a b c = mass n b c a := by
  induction n generalizing a b c with
  | zero =>
    simp [mass,tile,stage,center]
    split_ifs <;> omega
  | succ n ih =>
    have f : sgn n = 1 ∨ sgn n = -1 := by unfold sgn; split <;> simp
    have g : (↑(n%2) : ℤ) + sgn n = ↑((n+1)%2) := by unfold sgn; split <;> omega
    rw [advance _ _ _ _ (by omega) (by omega),advance n b c a (by omega) (by omega)]
    rw [ih (a-sgn n) b c (by omega) (by omega),
      ih a (b-sgn n) c (by omega) (by omega),
      ih a b (c-sgn n) (by omega) (by omega)]
    omega

theorem sector (n : ℕ) (a b c : ℤ) (e : a+b+c = ↑(n%2))
    (v : n = a.natAbs+b.natAbs+c.natAbs) (u : 0 < a) (w : b ≤ 0) :
    ∃ j < n, center a b c = red n j := by
  refine ⟨(c+↑(n/2)).toNat,by omega,?_⟩
  unfold red
  dsimp only
  split <;> apply Prod.ext <;> simp only [center] <;> omega

theorem reached (n : ℕ) (a b c : ℤ) (e : a+b+c = ↑(n%2))
    (v : n = a.natAbs+b.natAbs+c.natAbs) (p : 0 < n) :
    ∃ j < n, mass n a b c = row n j ∧
      (center a b c = red n j ∨ center b c a = red n j ∨ center c a b = red n j) := by
  have t := cyclic n a b c e v.le
  have s := cyclic n b c a (by omega) (by omega)
  rcases (show (0 < a ∧ b ≤ 0) ∨ (0 < b ∧ c ≤ 0) ∨ (0 < c ∧ a ≤ 0) by omega) with h|h|h
  · obtain ⟨j,l,g⟩ := sector _ _ _ _ e v h.1 h.2
    exact ⟨j,l,by rw [mass,g,row],Or.inl g⟩
  · obtain ⟨j,l,g⟩ := sector n b c a (by omega) (by omega) h.1 h.2
    exact ⟨j,l,by rw [t,mass,g,row],Or.inr (Or.inl g)⟩
  · obtain ⟨j,l,g⟩ := sector n c a b (by omega) (by omega) h.1 h.2
    exact ⟨j,l,by rw [t,s,mass,g,row],Or.inr (Or.inr g)⟩

end Coil
