import Descent
import PellCase
namespace Tri

lemma equation (m k j : ℕ) : m^2*T k = T j ↔
    (m:ℤ)^2*((k:ℤ)*(k+1))=(j:ℤ)*(j+1) := by
  constructor
  · intro h
    have e : m^2*(k*(k+1))=j*(j+1) := by
      rw [← two_T,← two_T,← h]; ring
    exact_mod_cast e
  · intro h
    exact T_eq_of _ _ _ (by exact_mod_cast h)

/-- Every possible multiplier index at a square, with no cutoff. -/
lemma square (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (∃ j, m^2*T k = T j) ↔ ∃ r : ℕ, (m:ℤ) = U (2*k+1) (r+2) := by
  let s : ℤ := 2*k+1
  have hs : 3 ≤ s := by unfold s; omega
  have hp : (2:ℤ) ≤ m := by omega
  constructor
  · rintro ⟨j,h⟩
    have e := (equation m k j).mp h
    let d : ℤ := m*s-(2*j+1)
    have a : norm s m d = 1 := by
      unfold norm d s
      linear_combination -4*e
    have b : d*(m*s+(2*j+1)) = (m:ℤ)^2-1 := by
      unfold d s
      linear_combination 4*e
    have c : (m:ℤ) < m*s+(2*j+1) := by nlinarith
    have hd : 0 < d := by
      by_contra! u
      nlinarith [mul_nonpos_of_nonpos_of_nonneg u (show 0 ≤ (m:ℤ)*s+(2*j+1) by omega)]
    have hd' : d < m := by
      by_contra! u
      nlinarith [mul_le_mul u c.le (by omega) (by omega)]
    obtain ⟨r,t,v⟩ := descend s m d hd.le hd' a
    cases r with
    | zero => rw [U] at v;omega
    | succ r => exact ⟨r,t⟩
  · rintro ⟨r,t⟩
    have e := orbit s hs (r+1)
    change (m:ℤ) = U s (r+2) at t
    rw [← t] at e
    let d := U s (r+1)
    have lt : d < m := e.2.1
    have a : norm s m d = 1 := e.2.2
    let y : ℤ := m*s-d
    have yp : 0 < y := by unfold y; nlinarith
    have b : y^2 = 1 + 4*((m:ℤ)^2*(k*(k+1))) := by
      unfold y
      unfold norm at a
      unfold s at *
      linear_combination a
    have odd : y%2 = 1 := by
      by_contra he
      have even : y=2*(y/2) := by omega
      rw [even,mul_pow] at b
      omega
    obtain ⟨j,hj⟩ : ∃ j : ℕ, y = 2*(j:ℤ)+1 := ⟨(y/2).toNat,by omega⟩
    refine ⟨j,(equation m k j).mpr ?_⟩
    rw [hj] at b
    linarith
end Tri
