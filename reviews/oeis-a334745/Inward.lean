import Growth

namespace Coil

theorem min_level {a b c : ℤ} {n : ℕ} (hn : a+b+c=0 ∨ a+b+c=1)
    (h : mass n a b c ≠ 0) : a.natAbs + b.natAbs + c.natAbs ≤ n := by
  obtain ⟨i,j,k,e,f,g⟩ := support _ _ h
  simp [center] at e
  have e1 : a = i := by omega
  have e2 : b = j := by omega
  have e3 : c = k := by omega
  rwa [e1,e2,e3]

theorem outside (n : ℕ) (a b c : ℤ) (hn : a+b+c=0 ∨ a+b+c=1)
    (h : n < a.natAbs + b.natAbs + c.natAbs) : mass n a b c = 0 := by
  by_contra ne
  have := min_level hn ne
  omega

theorem advance (n : ℕ) (a b c : ℤ) (hn : a+b+c=0 ∨ a+b+c=1)
    (h : n < a.natAbs + b.natAbs + c.natAbs) :
    mass (n+1) a b c = mass n (a-sgn n) b c + mass n a (b-sgn n) c + mass n a b (c-sgn n) := by
  have t : ¬ (stage n).used (center a b c) := by
    intro u
    obtain ⟨j,hj,z⟩ := used _ _ u
    exact z (outside j _ _ _ hn (by omega))
  change grow n (stage n) (center a b c) = _
  rw [grow,if_neg t]
  change tile n _ + tile n _ + tile n _ = _
  unfold mass
  have e : parentA n (center a b c) = center (a-sgn n) b c := by
    simp [parentA,center]; ring
  have f : parentB n (center a b c) = center a (b-sgn n) c := by
    simp [parentB,center]; constructor <;> ring
  have g : parentC n (center a b c) = center a b (c-sgn n) := by
    simp [parentC,center]; constructor <;> ring
  rw [e,f,g]

end Coil
