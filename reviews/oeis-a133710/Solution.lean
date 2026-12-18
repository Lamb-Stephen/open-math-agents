import Column
import Algebra
namespace Covers

noncomputable def a (n : ℕ) := (covers n 3 : ℤ)

theorem actual (n : ℕ) (h : 0 < n) : a n = Maple.a n :=
  (formula n h).trans (R06A133710.a_eq n).symm

theorem main : (∀ n : ℕ, 8 ≤ n →
      a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
        21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 7 =
      PowerSeries.X ^ 2 * (3 + 14 * PowerSeries.X - 51 * PowerSeries.X ^ 2 +
        60 * PowerSeries.X ^ 3 - 31 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 5) := by
  constructor
  · intro n hn
    simp only [actual _ (by omega : 0 < n), actual _ (by omega : 0 < n-1),
      actual _ (by omega : 0 < n-2), actual _ (by omega : 0 < n-3),
      actual _ (by omega : 0 < n-4), actual _ (by omega : 0 < n-5),
      actual _ (by omega : 0 < n-6), actual _ (by omega : 0 < n-7)]
    exact Maple.algebra.1 n hn
  · have z : a 0 = 0 := by
      unfold a covers
      have em : IsEmpty {s : Sym (Finset (Fin 3)) 0 // IsCover s} := by
        constructor
        rintro ⟨s,h⟩
        obtain ⟨x,hx,_⟩ := h.2.1 0
        have : s = 0 := Subsingleton.elim _ _
        rw [this] at hx
        change x ∈ (0 : Multiset (Finset (Fin 3))) at hx
        simp at hx
      simp
    have f : (fun n => (a n : ℚ)) = (fun n => if n = 0 then 0 else (Maple.a n : ℚ)) := by
      funext n
      by_cases h : n = 0
      · simp [h,z]
      · simp [h,actual n (by omega)]
    rw [f]
    exact Maple.algebra.2
end Covers
#print axioms Covers.step
#print axioms Covers.translation
#print axioms Covers.formula
#print axioms Covers.actual
#print axioms Covers.main
