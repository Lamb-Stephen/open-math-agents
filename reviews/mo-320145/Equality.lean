import Exact
namespace Narrow
open Nat
lemma dyadic (k : ℕ) (hk : 0 < k) (h : k ≤ k.factorial.factorization 2 + 1) :
    ∃ e : ℕ, k=2^e := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · rw [show k=2*j by omega,factorization_factorial_mul prime_two] at h
      obtain ⟨e,he⟩ := ih j (by omega) (by omega) (by omega)
      exact ⟨e+1,by rw [pow_succ',← he];omega⟩
    · by_cases z : j=0
      · exact ⟨0,by rw [pow_zero];omega⟩
      rw [hj,factorial_succ,factorization_mul (by omega) (factorial_ne_zero _),
        Finsupp.add_apply,factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*j+1),
        factorization_factorial_mul prime_two] at h
      have := valBound j (by omega)
      omega

theorem equality (n : ℕ) (hn : 0<n) :
    (∃ d : ℕ, fits n d ∧ n.factorial = 2^(n-1)*d) ↔ ∃ e : ℕ, n=2^e := by
  constructor
  · rintro ⟨d,_,hd⟩
    have g := (prime_two.pow_dvd_iff_le_factorization (factorial_ne_zero n)).mp
      (show 2^(n-1) ∣ n.factorial from ⟨d,hd⟩)
    exact dyadic n hn (by omega)
  · rintro ⟨e,rfl⟩
    exact ⟨width (2^e),(exactWidth e).1,by rw [mul_comm,width_eq]⟩
end Narrow
