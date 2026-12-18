import Recurrences
import Lucas
import Third
namespace Cycle
open Kind

theorem plain_total (n : ℕ) (hn : 4 ≤ n) : (total plain n : ℤ) = Lucas.lucas n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 5
    · obtain ⟨a,b⟩ := start_plain
      interval_cases n <;> simp only [a,b] <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
    rw [rec_plain,Nat.cast_add,ih (m+4) (by omega) (by omega), ih (m+3) (by omega) (by omega)]
    simp only [Lucas.lucas,Nat.fib_add_two,Nat.cast_add]
    ring

theorem third_total (n : ℕ) (hn : 4 ≤ n) : (total third n : ℤ) = Third.e n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 8
    · obtain ⟨a,b,c,d,e⟩ := start_third
      interval_cases n <;> simp only [a,b,c,d,e] <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n=m+9 := ⟨n-9,by omega⟩
    rw [Third.e,← ih (m+7) (by omega) (by omega),← ih (m+4) (by omega) (by omega),
      ← Nat.cast_add]
    exact congrArg Nat.cast (rec_third (m+1))

theorem tight_total (n : ℕ) (hn : 4 ≤ n) : total tight n = if n%2=0 then 2 else n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 7
    · obtain ⟨a,b,c,d⟩ := start_tight
      interval_cases n <;> simp only [a,b,c,d] <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n=m+7 := ⟨n-7,by omega⟩
    have h := rec_tight m
    rw [ih (m+3) (by omega) (by omega),ih (m+5) (by omega) (by omega)] at h
    split_ifs at * <;> omega
end Cycle
