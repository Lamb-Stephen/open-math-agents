import Paths

namespace Cube
open Finset
open scoped symmDiff
variable {m : ℕ}

theorem shift_sum (x : V m) (f : V m → ℕ) :
    (∑ y : V m, f (x ∆ y)) = ∑ y : V m, f y :=
  Fintype.sum_equiv (shift x) _ f (by intro y; rfl)

def entry (x y : V m) : ℕ := if x ∆ y ∈ moves m then 1 else 0
def deg (x : V m) := ∑ y : V m, entry x y

theorem degree (x : V m) : deg x = (moves m).card := by
  unfold deg entry
  rw [shift_sum x (fun s => if s ∈ moves m then 1 else 0)]
  simp

noncomputable def transmission (x : V m) := ∑ y : V m, dist x y

theorem weight (x : V m) :
    transmission x = ∑ s : V m, cost m s.card := by
  unfold transmission
  simp_rw [distance]
  exact shift_sum x (fun s => cost m s.card)

theorem mirror (x : V m) :
    transmission x = ∑ s : V m, cost m (s.card+1) := by
  rw [weight]
  symm
  apply Fintype.sum_equiv (shift (univ : V m))
  intro s
  change cost m (s.card+1) = cost m (univ ∆ s).card
  rw [symmDiff_comm,inv,card_compl,Fintype.card_fin]
  have t := card_le_univ s
  rw [Fintype.card_fin] at t
  unfold cost
  omega

theorem twice (x : V m) :
    2 * transmission x + (m+1)*m.choose (m/2) = (m+1)*2^m := by
  rw [two_mul]
  conv => lhs; lhs; lhs; rw [weight]
  rw [mirror,← sum_add_distrib]
  have h := sum_powerset_apply_card (x := (univ : V m)) (fun k => cost m k + cost m (k+1))
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  rw [h,pascal,full]

/-- Sum of the entries of (A + D)d, where d is the degree vector. -/
noncomputable def mti (m : ℕ) : ℕ :=
  ∑ x : V m, ∑ y : V m, (entry x y + dist x y) * deg y

theorem per_row (x : V m) :
    (∑ y : V m, (entry x y + dist x y) * deg y) =
    ((moves m).card + transmission (∅ : V m)) * (moves m).card := by
  simp_rw [degree]
  rw [← sum_mul,sum_add_distrib,← deg,degree,← transmission,weight x,weight (∅ : V m)]

theorem total (m : ℕ) :
    mti m = 2^m * (((moves m).card + transmission (∅ : V m)) * (moves m).card) := by
  unfold mti
  simp_rw [per_row]
  simp [Fintype.card_finset]

end Cube
