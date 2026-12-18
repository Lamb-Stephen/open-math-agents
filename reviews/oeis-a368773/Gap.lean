import Triangle
namespace Anti
noncomputable section
open PowerSeries
abbrev PS := PowerSeries ℚ
def t (d n : ℕ) : ℚ :=
  if d ≤ n ∧ (n-d)%2 = 0 then T ((n+d)/2) ((n-d)/2) else 0
def F (d : ℕ) : PS := mk (t d)
@[simp] lemma cf (d n : ℕ) : coeff n (F d) = t d n := coeff_mk _ _
@[simp] lemma cc (d : ℕ) : constantCoeff (F d) = t d 0 := by rw [← coeff_zero_eq_constantCoeff_apply, cf]
lemma small {d n : ℕ} (h : n < d) : t d n = 0 := if_neg (by omega)

lemma step (d n : ℕ) :
    t (d+1) (n+2) + 3*t (d+1) n = 2*t d (n+1) + 2*t (d+2) (n+1) := by
  unfold t
  split_ifs <;> try omega
  all_goals try ring1
  all_goals first
    | rw [show (n+2+(d+1))/2=(n+(d+1))/2+1 by omega,
        show (n+2-(d+1))/2=(n-(d+1))/2+1 by omega,
        localStep (by omega),
        show (n+1+d)/2=(n+(d+1))/2 by omega,
        show (n+1-d)/2=(n-(d+1))/2+1 by omega,
        show (n+1+(d+2))/2=(n+(d+1))/2+1 by omega,
        show (n+1-(d+2))/2=(n-(d+1))/2 by omega]; ring
    | rw [show (n+2+(d+1))/2=n+2 by omega,
        show (n+2-(d+1))/2=0 by omega, show (n+1+d)/2=n+1 by omega,
        show (n+1-d)/2=0 by omega, first]; ring

lemma diagonal (n : ℕ) : t 0 (n+2) + t 0 n = 2*t 1 (n+1) := by
  unfold t
  split_ifs <;> try omega
  all_goals try ring1
  rw [show (n+2+0)/2=n/2+1 by omega, show (n+2-0)/2=n/2+1 by omega,
    show (n+1-1)/2=n/2 by omega, border]
  simp

lemma base : F 0 + X*(X*F 0) = 1 + X*(F 1 + F 1) := by
  ext n
  match n with
  | 0 => simp [t,origin]
  | 1 => simp [t]
  | n+2 =>
    simp only [map_add,coeff_succ_X_mul,cf,coeff_one, Nat.succ_ne_zero,if_false]
    linear_combination diagonal n

lemma side (d : ℕ) :
    F (d+1) + X*(X*(F (d+1)+F (d+1)+F (d+1))) + (if d=0 then X else 0) =
    X*(F d + F d + F (d+2) + F (d+2)) := by
  ext n
  match n with
  | 0 => split <;> simp [t]
  | 1 =>
    cases d with
    | zero => norm_num [t,origin,one]
    | succ d => simp [t]
  | n+2 =>
    split <;> simp only [map_add,coeff_succ_X_mul,cf,coeff_X,map_zero,
      show n+2 ≠ 1 by omega, if_false] <;> linear_combination step d n
end
end Anti
