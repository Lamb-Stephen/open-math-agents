import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Coil
abbrev Pt := ℤ × ℤ

def radius (p : Pt) := max p.1.natAbs p.2.natAbs
def last (r : ℕ) := 4*r*(r+1)
theorem step (r : ℕ) : last (r+1) = last r + 8*(r+1) := by unfold last; ring
theorem mono : StrictMono last := strictMono_nat_of_lt_succ (fun r => by rw [step]; omega)

/-- Offset 1 to 8r around the square, starting just above its lower right corner. -/
def offset (p : Pt) : ℕ :=
  let r : ℤ := radius p
  let x := p.1
  let y := p.2
  (if x = r ∧ -r < y then r+y else if y = r then 3*r-x
   else if x = -r then 5*r-y else 7*r+x).toNat

def stamp (p : Pt) := last (radius p-1) + offset p

def trace (r j : ℕ) : Pt :=
  let a : ℤ := r
  let b : ℤ := j
  if j ≤ 2*r then (a,b-a)
  else if j ≤ 4*r then (3*a-b,a)
  else if j ≤ 6*r then (-a,5*a-b)
  else (b-7*a,-a)

theorem corner (p : Pt) (h : radius p = 0) : p = (0,0) := by
  unfold radius at h
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem bounds (p : Pt) (r : ℕ) (e : radius p = r+1) :
    0 < offset p ∧ offset p ≤ 8*(r+1) := by
  unfold offset
  rw [e]
  unfold radius at e
  dsimp only
  split_ifs <;> omega

theorem time_bounds (p : Pt) (r : ℕ) (e : radius p = r+1) :
    last r < stamp p ∧ stamp p ≤ last (r+1) := by
  have b := bounds p r e
  rw [stamp,e,Nat.add_sub_cancel,step]
  omega

theorem earlier (p q : Pt) (h : radius p < radius q) : stamp p < stamp q := by
  have u : stamp p ≤ last (radius p) := by
    cases e : radius p with
    | zero => rw [corner p e]; decide
    | succ r => exact (time_bounds p r e).2
  cases e : radius q with
  | zero => omega
  | succ r =>
    exact lt_of_le_of_lt (u.trans (mono.monotone (show radius p ≤ r by omega))) (time_bounds q r e).1

theorem trace_radius (r j : ℕ) (a : 1 ≤ j) (b : j ≤ 8*r) : radius (trace r j) = r := by
  simp only [trace]
  split_ifs <;> simp only [radius] <;> omega

theorem trace_offset (r j : ℕ) (a : 1 ≤ j) (b : j ≤ 8*r) : offset (trace r j) = j := by
  unfold offset
  rw [trace_radius _ _ a b]
  simp only [trace]
  split_ifs <;> dsimp only <;> omega

theorem trace_back (p : Pt) : trace (radius p) (offset p) = p := by
  unfold trace offset
  generalize e : radius p = r
  unfold radius at e
  dsimp only
  split_ifs <;> apply Prod.ext <;> dsimp only <;> omega

theorem bij : Function.Bijective stamp := by
  constructor
  · intro p q h
    have u : radius p = radius q := by
      rcases lt_trichotomy (radius p) (radius q) with l|l|l
      · exact False.elim ((earlier p q l).ne h)
      · exact l
      · exact False.elim ((earlier q p l).ne h.symm)
    unfold stamp at h
    rw [u] at h
    have v := Nat.add_left_cancel h
    exact (trace_back p).symm.trans (by rw [u,v,trace_back])
  · intro t
    by_cases e : t = 0
    · exact ⟨(0,0),e.symm⟩
    have h : ∃ r, t ≤ last r := ⟨t,by unfold last; nlinarith⟩
    have upper := Nat.find_spec h
    have lower : ∀ m < Nat.find h, ¬ t ≤ last m := fun _ u => Nat.find_min h u
    cases a : Nat.find h with
    | zero => rw [a] at upper; exact False.elim (e (Nat.eq_zero_of_le_zero upper))
    | succ r =>
      rw [a] at upper lower
      rw [step] at upper
      have l := lower r (Nat.lt_succ_self r)
      let j := t-last r
      have h1 : 1 ≤ j := by omega
      have h2 : j ≤ 8*(r+1) := by omega
      refine ⟨trace (r+1) j,?_⟩
      rw [stamp,trace_radius _ _ h1 h2,trace_offset _ _ h1 h2,Nat.add_sub_cancel]
      omega

end Coil
