import Readout
import Binomial

namespace Coil
open Side

def tri (n : ℕ) := n*(n+1)/2

theorem even_row (r j : ℕ) (h : j < 2*(r+1)) :
    a (2*(tri (2*r+1)+j)+1) = row (2*(r+1)) j := by
  have e : tri (2*r+1) = 2*r*(r+1)+(r+1) := by
    rw [tri,show (2*r+1)*(2*r+1+1)=2*(2*r*(r+1)+(r+1)) by ring]
    omega
  rw [e]
  rcases lt_trichotomy j (r+1) with l|l|l
  · rw [evenL _ _ l]
    by_cases z : j = 0
    · subst j
      have t := block east r (r+1) (by omega) le_rfl
      simp only [idSide,Nat.choose_self] at t
      rw [Nat.choose_zero_right]
      refine Eq.trans ?_ t
      congr 1
      unfold last; ring
    · rw [← block north r j (by omega) (by omega)]
      congr 1
      simp only [last,idSide]; ring
  · subst j
    have t := block north r (r+1) (by omega) le_rfl
    simp only [idSide,Nat.choose_self] at t
    rw [evenR _ _ le_rfl,Nat.sub_self,Nat.choose_zero_right]
    refine Eq.trans ?_ t
    congr 1
    unfold last; ring
  · rw [evenR _ _ (by omega),← block west r (j-(r+1)) (by omega) (by omega)]
    congr 1
    simp only [last,idSide]
    rw [show 2*r*(r+1)+ (r+1) + j = 2*r*(r+1)+(2*(r+1)+(j-(r+1))) by omega]
    ring

theorem odd_row (r j : ℕ) (h : j < 2*r+1) :
    a (2*(tri (2*r)+j)+1) = row (2*r+1) j := by
  have e : tri (2*r) = 2*r*r+r := by
    rw [tri,show 2*r*(2*r+1)=2*(2*r*r+r) by ring]
    omega
  rw [e]
  by_cases l : j ≤ r
  · rw [oddL _ _ l]
    cases r with
    | zero =>
      have z : j = 0 := by omega
      subst j
      exact first
    | succ r =>
      by_cases z : j = 0
      · subst j
        have t := block west r (r+1) (by omega) le_rfl
        simp only [idSide,Nat.choose_self] at t
        rw [Nat.choose_zero_right]
        refine Eq.trans ?_ t
        congr 1
        unfold last; ring
      · rw [← block south r j (by omega) l]
        congr 1
        simp only [last,idSide]; ring
  · rw [oddR _ _ (by omega),← block east r (j-r) (by omega) (by omega)]
    congr 1
    simp only [last,idSide]
    rw [show 2*r*r+r+j = 2*r*r+2*r+(j-r) by omega]
    ring

end Coil
