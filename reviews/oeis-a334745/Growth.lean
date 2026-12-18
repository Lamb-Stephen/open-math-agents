import Order

namespace Coil

/-- Lattice point (x,y) in the triangle model denotes (√3 x,y).
The three vectors from the center to the vertices start at (0,2), (−1,−1),
(1,−1) and change sign at every generation. -/
def sgn (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

def parentA (n : ℕ) (p : Pt) : Pt := (p.1,p.2-4*sgn n)
def parentB (n : ℕ) (p : Pt) : Pt := (p.1+2*sgn n,p.2+2*sgn n)
def parentC (n : ℕ) (p : Pt) : Pt := (p.1-2*sgn n,p.2+2*sgn n)

structure Drawing where
  used : Pt → Bool
  label : Pt → ℕ

def grow (n : ℕ) (d : Drawing) (p : Pt) :=
  if d.used p then 0 else
    d.label (parentA n p) + d.label (parentB n p) + d.label (parentC n p)

def stage : ℕ → Drawing
  | 0 => ⟨fun p => p == (0,0), fun p => if p = (0,0) then 1 else 0⟩
  | n+1 =>
    let d := stage n
    ⟨fun p => d.used p || grow n d p != 0, grow n d⟩

def tile (n : ℕ) (p : Pt) := (stage n).label p

/-- Signed counts of reflections in the three directions. -/
def center (a b c : ℤ) : Pt := (2*(c-b),4*a-2*b-2*c)
def mass (n : ℕ) (a b c : ℤ) := tile n (center a b c)

theorem support (n : ℕ) (p : Pt) (h : tile n p ≠ 0) :
    ∃ a b c : ℤ, p = center a b c ∧ a+b+c = ↑(n%2) ∧
    a.natAbs + b.natAbs + c.natAbs ≤ n := by
  induction n generalizing p with
  | zero =>
    simp [tile,stage] at h
    exact ⟨0,0,0,h,rfl,by decide⟩
  | succ n ih =>
    have v : 0 < tile n (parentA n p) + tile n (parentB n p) + tile n (parentC n p) := by
      change grow n (stage n) p ≠ 0 at h
      unfold grow at h
      split at h
      · contradiction
      exact Nat.pos_of_ne_zero h
    have u : (n%2:ℕ) + sgn n = (↑((n+1)%2) : ℤ) := by
      unfold sgn; split <;> omega
    have t : sgn n = 1 ∨ sgn n = -1 := by unfold sgn; split <;> simp
    have w : tile n (parentA n p) ≠ 0 ∨ tile n (parentB n p) ≠ 0 ∨
        tile n (parentC n p) ≠ 0 := by omega
    rcases w with ha|hb|hc
    · obtain ⟨a,b,c,e,f,g⟩ := ih _ ha
      simp [parentA,center] at e
      exact ⟨a+sgn n,b,c,Prod.ext (by simp [center]; omega) (by simp [center]; omega),by omega,by omega⟩
    · obtain ⟨a,b,c,e,f,g⟩ := ih _ hb
      simp [parentB,center] at e
      exact ⟨a,b+sgn n,c,Prod.ext (by simp [center]; omega) (by simp [center]; omega),by omega,by omega⟩
    · obtain ⟨a,b,c,e,f,g⟩ := ih _ hc
      simp [parentC,center] at e
      exact ⟨a,b,c+sgn n,Prod.ext (by simp [center]; omega) (by simp [center]; omega),by omega,by omega⟩

theorem used (n : ℕ) (p : Pt) (h : (stage n).used p) :
    ∃ j ≤ n, tile j p ≠ 0 := by
  induction n with
  | zero =>
    simp [stage] at h
    exact ⟨0,le_rfl,by simp [tile,stage,h]⟩
  | succ n ih =>
    change ((stage n).used p || grow n (stage n) p != 0) = true at h
    rcases Bool.or_eq_true_iff.mp h with a|b
    · obtain ⟨j,l,u⟩ := ih a
      exact ⟨j,by omega,u⟩
    · exact ⟨n+1,le_rfl,by change grow n (stage n) p ≠ 0; simpa using b⟩

end Coil
