import Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Defs

namespace Coil

noncomputable def locate := (Equiv.ofBijective stamp bij).symm
theorem at_time (p : Pt) : locate (stamp p) = p := (Equiv.ofBijective stamp bij).symm_apply_apply _

noncomputable def value (p : Pt) : ℕ :=
  if stamp p < 2 then 1 else
    let read := fun q : Pt => if _h : stamp q < stamp p then value q else 0
    read (p.1-1,p.2-1) + read (p.1-1,p.2+1) + read (p.1+1,p.2-1) + read (p.1+1,p.2+1)
termination_by stamp p

noncomputable def a (n : ℕ) := value (locate (n-1))

noncomputable def seen (p q : Pt) := if stamp q < stamp p then value q else 0

inductive Side | east | north | west | south
open Side
def rot : Side → ℤ → ℤ → Pt
  | east,x,y => (x,y)
  | north,x,y => (-y,x)
  | west,x,y => (-x,-y)
  | south,x,y => (y,-x)

theorem rad (s : Side) (x y : ℤ) : radius (rot s x y) = max x.natAbs y.natAbs := by
  cases s <;> simp [radius,rot,max_comm]

set_option maxHeartbeats 800000 in
theorem sum_rule (s : Side) (x y : ℤ) (h : 2 ≤ stamp (rot s x y)) :
    value (rot s x y) =
    seen (rot s x y) (rot s (x-1) (y-1)) + seen (rot s x y) (rot s (x-1) (y+1)) +
    seen (rot s x y) (rot s (x+1) (y-1)) + seen (rot s x y) (rot s (x+1) (y+1)) := by
  rw [value,if_neg (by omega)]
  simp only [seen,dite_eq_ite]
  have m (z : ℤ) : -(z-1) = -z+1 := by omega
  have n (z : ℤ) : -(z+1) = -z-1 := by omega
  cases s <;> simp only [rot,m,n] <;> ac_rfl

theorem prior {p q : Pt} (h : radius q < radius p) : seen p q = value q :=
  if_pos (earlier _ _ h)
theorem future {p q : Pt} (h : radius p < radius q) : seen p q = 0 :=
  if_neg (earlier _ _ h).not_gt

def pos (s : Side) (r j : ℕ) := rot s r (2*(j:ℤ)-r)

theorem on_ring (s : Side) (r j : ℕ) (h : j ≤ r) : radius (pos s r j) = r := by
  rw [pos,rad]; omega

theorem not_seed (s : Side) (r j : ℕ) (h : j ≤ r+1) :
    2 ≤ stamp (pos s (r+1) j) := by
  have g := (time_bounds _ _ (on_ring s (r+1) j h)).1
  by_cases e : r = 0
  · subst r
    have casesj : j = 0 ∨ j = 1 := by omega
    rcases casesj with rfl|rfl <;> cases s <;> decide
  have z := mono (show 0 < r by omega)
  change 0 < last r at z
  omega

theorem inward (s : Side) (r j : ℕ) (h : j ≤ r+1) :
    value (pos s (r+1) j) =
    (if j = 0 then 0 else value (pos s r (j-1))) +
    (if j ≤ r then value (pos s r j) else 0) := by
  have u := not_seed s r j h
  have f (z : ℤ) : seen (pos s (r+1) j) (rot s ((↑(r+1:ℕ) : ℤ)+1) z) = 0 := by
    apply future
    rw [on_ring _ _ _ h,rad]
    omega
  unfold pos at *
  rw [sum_rule _ _ _ u,f,add_zero,f,add_zero]
  congr 1
  · split
    · apply future; rw [rad,rad]; omega
    · rw [prior (by rw [rad,rad]; omega)]
      congr 2 <;> omega
  · split
    · rw [prior (by rw [rad,rad]; omega)]
      congr 2 <;> omega
    · apply future; rw [rad,rad]; omega

end Coil
