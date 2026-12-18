import Cycle
import Denominator
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.Order.MonotoneConvergence

namespace Decimal
open Filter Topology
noncomputable section

def num (a b : ℕ) : ℕ → ℝ
| 0 => a
| n+1 => num a b n + (digit (num a b n/b) (n+1) : ℝ)/10^(n+1)

lemma read (b x n : ℕ) :
    digit (((x:ℝ)/10^n)/b) (n+1) = out b x := by
  unfold digit out
  have e : (x:ℝ)/10^n/b*10^(n+1) = ((↑(10*x:ℕ)):ℝ)/b := by
    by_cases h : b=0
    · simp [h]
    push_cast
    rw [pow_succ]
    field_simp
  rw [e,← Int.natCast_floor_eq_floor (by positivity),Nat.floor_div_eq_div]
  norm_cast

lemma scale (a b n : ℕ) : num a b n = (A a b n:ℝ)/10^n := by
  induction n with
  | zero => simp [num,A]
  | succ n ih =>
    rw [num,ih,read,A,pow_succ]
    push_cast
    field_simp

lemma repeats (a b : ℕ) (hb : 0 < b) :
    ∃ N p : ℕ, 0 < p ∧ N+p ≤ b ∧ ∀ n, N ≤ n →
      digit (num a b (n+p)/b) (n+p+1) = digit (num a b n/b) (n+1) := by
  obtain ⟨N,p,hp,e,r⟩ := repeatState a b hb
  refine ⟨N,p,hp,e,fun n hn => ?_⟩
  rw [scale,scale,read,read,r n hn]

lemma converges (a b : ℕ) : ∃ x, Tendsto (num a b) atTop (𝓝 x) := by
  have m : Monotone (num a b) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [num,scale,read]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have u (n : ℕ) : A a b n + 1 ≤ (a+1)*10^n := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [A,pow_succ,← mul_assoc]
      have := Nat.mod_lt (10*A a b n/b) (by decide : 0<10)
      unfold out
      omega
  have bound : BddAbove (Set.range (num a b)) := by
    refine ⟨(a:ℝ)+1,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [scale,div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_trans (Nat.le_succ _) (u n))
  exact ⟨_,tendsto_atTop_ciSup m bound⟩
end
end Decimal
