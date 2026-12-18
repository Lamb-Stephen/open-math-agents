import Window
namespace Decimal
noncomputable section

lemma lattice {x y : ℝ} {D : ℤ} (p : 0 < (D:ℝ)) (m : ℤ)
    (grid : D*x = m) (lo : 0 ≤ D*(y-x)) (hi : D*(y-x) < 1) :
    ⌊y⌋ = ⌊x⌋ := by
  have h : m < D*(⌊x⌋+1) := by
    have e := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) p
    rw [grid] at e
    exact_mod_cast e
  have k : (m:ℝ)+1 ≤ D*((⌊x⌋:ℝ)+1) := by
    exact_mod_cast (show m+1 ≤ D*(⌊x⌋+1) by omega)
  rw [Int.floor_eq_iff]
  constructor
  · exact (Int.floor_le _).trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right lo p))
  · exact lt_of_mul_lt_mul_left (by linarith) p.le

def approx (u v a n : ℕ) (z : ℤ) : ℝ :=
    (10:ℝ)^(n+1)*a*v/u + 10*z*a*v/(u:ℝ)^2

lemma rounded (a b u v n : ℕ) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (big : 10*a*v^2 < 10^n) (h : ok a b u v n) :
    ⌊(a:ℝ)/den a b n*10^(n+1)⌋ = ⌊approx u v a n (Z a b u v n)⌋ := by
  let z := Z a b u v n
  have up : (0:ℝ)<u := by positivity
  have vp : (0:ℝ)<v := by positivity
  have dp : (1:ℝ) ≤ den a b n := by
    have e := inc a b (Nat.zero_le n)
    rw [den] at e
    exact le_trans (by exact_mod_cast hb) e
  have dp' : 0 < den a b n := by linarith
  have z0 : (0:ℝ) ≤ z := by exact_mod_cast h.1
  have zv : (z:ℝ) ≤ v := by exact_mod_cast h.2
  have eq : (z:ℝ) = 10^n*((u:ℝ)-v*den a b n) := by
    unfold z Z
    push_cast
    rw [grid]
    ring
  have error : (u:ℝ)^2*((a:ℝ)/den a b n*10^(n+1)-approx u v a n z) =
      10*a*(z:ℝ)^2/(10^n*den a b n) := by
    unfold approx
    rw [eq,pow_succ (10:ℝ) n]
    field_simp
    ring
  apply lattice (D:=(u:ℤ)^2) (by push_cast;positivity)
    (10^(n+1)*a*v*u + 10*z*a*v)
  · unfold approx
    push_cast
    field_simp
    ring
  · push_cast
    rw [error]
    positivity
  · push_cast
    rw [error,div_lt_iff₀ (by positivity),one_mul]
    calc
      _ ≤ 10*(a:ℝ)*v^2 := by gcongr
      _ < (10:ℝ)^n := by exact_mod_cast big
      _ ≤ _ := le_mul_of_one_le_right (by positivity) dp
end
end Decimal
