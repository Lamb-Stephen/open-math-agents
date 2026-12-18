import Recursion
import Mathlib.Algebra.Polynomial.Coeff
namespace Pack
open Finset Polynomial
variable {ι E : Type} [DecidableEq ι]

lemma above (T : List (E × E)) (S : Finset ι) (f : E → Site ι)
    (d : ℕ) (hd : S.card < d) : (formula S f T).coeff d = 0 := by
  induction T generalizing S f with
  | nil => simp [formula,coeff_X_pow,hd.ne,hd.ne']
  | cons e T ih =>
    obtain ⟨a,b⟩ := e
    rw [formula]
    split_ifs <;> simp only [coeff_zero,coeff_sub,ih S f hd]
    rw [ih _ _ (lt_of_le_of_lt (card_le_card (erase_subset _ _)) hd),sub_zero]

lemma top (T : List (E × E)) (S : Finset ι) (f : E → Site ι)
    (hs : ∀ a, (f a).1 ∈ S) (hn : ∀ e ∈ T, f e.1 ≠ f e.2) :
    (formula S f T).coeff S.card = 1 := by
  induction T with
  | nil => simp [formula,coeff_X_pow]
  | cons e T ih =>
    obtain ⟨a,b⟩ := e
    have he : f a ≠ f b := hn (a,b) (by simp)
    have ht := ih (fun e h => hn e (List.mem_cons_of_mem _ h))
    rw [formula]
    split_ifs with h g
    · exact False.elim (he (Prod.ext h g))
    · exact ht
    rw [coeff_sub, ht, above _ _ _ _ (card_erase_lt_of_mem (hs b)), sub_zero]

end Pack
