import Window
namespace Decimal

def run (a b : ℕ) : ℕ → ℕ
| 0 => b
| n+1 => 10*run a b n + (a*10^n*10^(n+1)/run a b n)%10

theorem machine (a b n : ℕ) : B a b n = (run a b n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (run a b n:ℝ) = 10^n*den a b n := by
      have g := grid a b n
      rwa [ih,Int.cast_natCast] at g
    have d : (a:ℝ)/den a b n*10^(n+1) = ((↑(a*10^n*10^(n+1):ℕ)):ℝ)/(run a b n) := by
      push_cast
      rw [e]
      by_cases h : den a b n = 0
      · simp [h]
      field_simp
    rw [B,ih,digit,d,← Int.natCast_floor_eq_floor (by positivity),
      Nat.floor_div_eq_div,run]
    norm_cast

def check (a b u v N : ℕ) : Bool :=
  (List.range (N+u*(v+1)+1)).all fun n =>
    let z : ℤ := 10^n*u-v*(run a b n:ℤ)
    decide (0 ≤ z ∧ z ≤ v)

lemma checked (a b u v N : ℕ) : check a b u v N = true ↔
    ∀ n ≤ N+u*(v+1), ok a b u v n := by
  simp [check,List.all_eq_true,ok,Z,machine]
end Decimal
