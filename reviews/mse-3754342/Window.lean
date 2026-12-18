import Numerator
namespace Decimal
open Filter Topology
noncomputable section

lemma bounds (x : ℝ) (n : ℕ) :
    0 ≤ (digit x n:ℝ) ∧ (digit x n:ℝ) ≤ 9 := by
  unfold digit
  exact_mod_cast (show 0 ≤ ⌊x*10^n⌋%10 ∧ ⌊x*10^n⌋%10 ≤ 9 by omega)

lemma steps (a b n : ℕ) :
    den a b n ≤ den a b (n+1) ∧
    den a b (n+1)+1/10^(n+1) ≤ den a b n+1/10^n := by
  have e := bounds ((a:ℝ)/den a b n) (n+1)
  rw [den,pow_succ]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg e.1 (by positivity))
  · field_simp
    linarith

lemma inc (a b : ℕ) : Monotone (den a b) :=
  monotone_nat_of_le_succ fun n => (steps a b n).1
lemma dec (a b : ℕ) : Antitone (fun n => den a b n+1/10^n) :=
  antitone_nat_of_succ_le fun n => (steps a b n).2

lemma existsLimit (a b : ℕ) :
    ∃ x, Tendsto (den a b) atTop (𝓝 x) ∧
      ∀ n, den a b n ≤ x ∧ x ≤ den a b n+1/10^n := by
  have h : BddAbove (Set.range (den a b)) := by
    refine ⟨den a b 0 + 1/10^0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/10^n))
      (dec a b (Nat.zero_le n))
  have t := tendsto_atTop_ciSup (inc a b) h
  have z : Tendsto (fun n : ℕ => (1:ℝ)/10^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ⟨_,t,fun n => ⟨le_of_tendsto_of_tendsto tendsto_const_nhds t
    ((eventually_ge_atTop n).mono (fun i hi => inc a b hi)),?_⟩⟩
  have e := t.add z
  rw [add_zero] at e
  exact le_of_tendsto e ((eventually_ge_atTop n).mono fun i hi => dec a b hi)

def B (a b : ℕ) : ℕ → ℤ
| 0 => b
| n+1 => 10*B a b n + digit (a/den a b n) (n+1)

lemma grid (a b n : ℕ) : (B a b n:ℝ) = 10^n*den a b n := by
  induction n with
  | zero => simp [B,den]
  | succ n ih =>
    rw [B,den,pow_succ]
    push_cast
    rw [ih]
    field_simp

def Z (a b u v n : ℕ) : ℤ := 10^n*u-v*B a b n
def ok (a b u v n : ℕ) := 0 ≤ Z a b u v n ∧ Z a b u v n ≤ v

lemma window (a b u v n : ℕ) (hv : 0 < v) :
    ok a b u v n ↔ den a b n ≤ (u:ℝ)/v ∧ (u:ℝ)/v ≤ den a b n+1/10^n := by
  have p : (0:ℝ) < v := by positivity
  rw [ok]
  have eq : (Z a b u v n:ℝ) = 10^n*((u:ℝ)-v*den a b n) := by
    unfold Z
    push_cast
    rw [grid]
    ring
  rw [show (0 ≤ Z a b u v n) = (0 ≤ (Z a b u v n:ℝ)) by norm_cast,
    show (Z a b u v n ≤ v) = ((Z a b u v n:ℝ) ≤ v) by norm_cast,eq]
  rw [le_div_iff₀ p,div_le_iff₀ p, mul_nonneg_iff_of_pos_left (by positivity)]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by field_simp;linarith⟩
  · rintro ⟨h,k⟩
    field_simp at k
    constructor <;> linarith
end
end Decimal
