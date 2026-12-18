import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
namespace Croft
open PowerSeries
noncomputable section

def series (f : ℕ → ℕ) : PowerSeries ℚ := mk (fun k => if k = 0 then 0 else (f (k-1) : ℚ))
def numerator (f : ℕ → ℕ) (p : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range p, X^(i+1)*C (f i : ℚ)

theorem coef (f : ℕ → ℕ) (p n : ℕ) :
    coeff (n+1) (numerator f p) = if n < p then (f n : ℚ) else 0 := by
  simp only [numerator,map_sum,coeff_mul_C,coeff_X_pow]
  simp [ite_mul]

theorem periodic (f : ℕ → ℕ) (p : ℕ) (h : ∀ n, f (n+p) = f n) :
    series f * (1-X^p) = numerator f p := by
  rw [mul_sub,mul_one]
  ext n
  cases n with
  | zero =>
    simp [series,numerator]
  | succ n =>
    rw [map_sub,coeff_mul_X_pow',coef]
    by_cases hn : n < p
    · rcases (show n+1 ≤ p by omega).eq_or_lt with e|e
      · subst p
        simp [series]
      · simp [series,hn,not_le.mpr e]
    · obtain ⟨i,rfl⟩ : ∃ i, n = i+p := ⟨n-p,by omega⟩
      rw [if_pos (by omega),show i+p+1-p=i+1 by omega,if_neg hn]
      simp [series,h]

theorem factor :
    (1-X)*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1-X^2+X^4)*
      (1+X^4)*(1-X^4+X^8) = (1-X^24 : PowerSeries ℚ) := by ring
end
end Croft
