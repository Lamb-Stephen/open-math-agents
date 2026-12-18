import Jump
import Bounds
namespace Row
variable {h x : ℕ}

lemma lowerAux (hx : h<x) (T : ℕ) (big : 6*(h+2) ≤ h+T) (t : ℕ) (ht : t ≤ T)
    (hd : 3 ≤ d h x t) (ho : Odd (d h x t)) (pot : 4*(h+t) ≤ 4*(h+2)+6*d h x t) :
    h+T+1 ≤ 2*d h x T := by
  by_cases hit : h+t+1 ≤ 2*d h x t
  · exact lowerStays hx (by omega) hit T ht
  obtain ⟨j,hj,le,m,o⟩ := jump hx t hd ho
  exact lowerAux hx T big (t+j) (by omega) (by omega) o (by omega)
termination_by T-t
decreasing_by omega

theorem effective (hh : 0<h) (hx : h<x) (ne : x ≠ h+2) (nz : h ≠ 1 ∨ x ≠ 2)
    (T : ℕ) (big : 6*(h+2) ≤ h+T) : 3*(h+T+1) ≤ 2*a h x T := by
  obtain ⟨b,o⟩ := start hx hh ne nz
  have := lowerAux hx T big 2 (by omega) b o (by omega)
  have := rep hx T
  omega

theorem exceptional (hx : h<x) (bad : x = h+2 ∨ h = 1 ∧ x = 2) (T : ℕ) (ht : 1 ≤ T) :
    a h x T = h+T+2 := by
  have m : d h x T = 1 := by
    induction T,ht using Nat.le_induction with
    | base =>
      rcases bad with e|⟨r,s⟩
      · have u := step hx 0
        rw [show d h x 0 = 1 by simp [d,a,e],Nat.gcd_one_left] at u
        exact Nat.add_right_cancel (show d h x 1 + 1 = 1+1 from u)
      · subst h; subst x; decide
    | succ t _ ih =>
      have := step hx t
      rw [ih,Nat.gcd_one_left] at this
      omega
  have := rep hx T
  omega

theorem main (hh : 0<h) (hx : h<x) :
    (∃ N, ∀ t : ℕ, N ≤ t → 3*(h+t+1) ≤ 2*a h x t) ↔
       x ≠ h+2 ∧ (h ≠ 1 ∨ x ≠ 2) := by
  constructor
  · rintro ⟨N,q⟩
    by_contra! bad
    have u := q (N+1) (by omega)
    have z := exceptional hx (by tauto) (N+1) (by omega)
    omega
  · rintro ⟨ne,nz⟩
    exact ⟨6*(h+2),fun t ht => effective hh hx ne nz t (by omega)⟩

theorem both (hh : 0<h) (hx : h<x) (ne : x ≠ h+2) (nz : h ≠ 1 ∨ x ≠ 2)
    (b : x ≤ 3*h) (T : ℕ) (big : 6*(h+2) ≤ h+T) :
    3*(h+T+1) ≤ 2*a h x T ∧ a h x T ≤ 3*(h+T) :=
  ⟨effective hh hx ne nz T big, upperStays 3 (by decide) b T⟩
#print axioms main
#print axioms both
#print axioms exceptional
#print axioms upperStays
end Row
