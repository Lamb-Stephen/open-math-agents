import Pulse
import Spacing
namespace Smooth
open Finset
noncomputable section

variable {n k j m : ℕ}

lemma impact (hm : 0<m) (p : pulse n k ((j:ℝ)/m) ≠ 0) :
    |4*(n:ℝ)*(n*j-k*m)| < m := by
  have mp : (0:ℝ)<m := by positivity
  have r := far p
  rw [show 4*(n:ℝ)^2*(j/m)-4*n*k = (4*n*(n*j-k*m))/m by field_simp,
    abs_div,abs_of_pos mp,div_lt_iff₀ mp,one_mul] at r
  exact r

lemma isolated (hm : 0<m) (s : Site n k) (le : m < 2*n)
    (p : pulse n k ((j:ℝ)/m) ≠ 0) : m=n ∧ j=k := by
  have e := abs_lt.mp (impact hm p)
  have w : (m:ℝ) < 2*n := by exact_mod_cast le
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have eq : n*j=k*m := by
    rcases lt_trichotomy (n*j) (k*m) with a|a|a
    · have q : (n:ℝ)*j+1 ≤ k*m := by exact_mod_cast Nat.succ_le_of_lt a
      nlinarith [e.1]
    · exact a
    · have q : (k:ℝ)*m+1 ≤ n*j := by exact_mod_cast Nat.succ_le_of_lt a
      nlinarith [e.2]
  have dv : n ∣ m := s.1.dvd_of_dvd_mul_left ⟨j,eq.symm⟩
  obtain ⟨u,hu⟩ := dv
  have b : u < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [← hu,mul_comm]; exact le
  have r : u ≠ 0 := by rintro rfl;simp at hu;omega
  rw [show u=1 by omega,mul_one] at hu
  subst m
  rw [mul_comm k] at eq
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hm eq⟩

lemma later (hn : large n) (s : Site n k) {l : ℕ} (t : Site m l)
    (lt : n<m) (p : pulse n k ((j:ℝ)/m) ≠ 0) : j+m.sqrt ≤ l := by
  have hm := Nat.zero_lt_of_lt lt
  have le : 2*n ≤ m := by
    by_contra! q
    exact lt.ne (isolated hm s q p).1.symm
  apply spacing hn s t le
  by_contra! a
  have u : (k+1:ℝ)*m < j*n := by exact_mod_cast a
  have h : (1:ℝ) ≤ n := by exact_mod_cast large_pos hn
  have r := (abs_lt.mp (impact hm p)).2
  have mp : (0:ℝ)<m := by positivity
  nlinarith [mul_lt_mul_of_pos_left u (show (0:ℝ)<n by linarith)]
end
end Smooth
