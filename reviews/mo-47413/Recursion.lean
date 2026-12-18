import Counts
import Widths
open Finset Polynomial
namespace Pack
variable {ι E : Type} [DecidableEq ι]

noncomputable def formula (S : Finset ι) (f : E → Site ι) : List (E × E) → ℤ[X]
  | [] => X ^ S.card
  | (a,b) :: T =>
    if (f a).1 = (f b).1 then
      if (f a).2 = (f b).2 then 0 else formula S f T
    else
      formula S f T - formula (S.erase (f b).1) (joinSite (f a) (f b) ∘ f) T

variable [Fintype ι] {N : ℕ} [NeZero N]

lemma keep (S : Finset ι) (f : E → Site ι) (a b : E) (T : List (E × E)) :
    good S f ((a,b)::T) N =
      (good S f T N).filter fun x => value x (f a) ≠ value x (f b) := by
  ext x
  simp [mem_filter,mem_good,clean,and_assoc,and_comm,and_left_comm]

theorem polynomial (T : List (E × E)) (S : Finset ι) (f : E → Site ι)
    (w : ι → ℕ) (h : valid S f w N) :
    eval (N:ℤ) (formula S f T) = ((good S f T N).card : ℤ) := by
  induction T generalizing S f w with
  | nil => simp [formula,base]
  | cons e T ih =>
    obtain ⟨a,b⟩ := e
    rw [formula,keep]
    split_ifs with hs he
    · have hf : ∀ x : ι → ZMod N, value x (f a) = value x (f b) :=
        fun x => (distinct_test h hs x).mpr he
      simp [hf]
    · have hf : ∀ x : ι → ZMod N, value x (f a) ≠ value x (f b) :=
        fun x => mt (distinct_test h hs x).mp he
      simp [hf,ih S f w h]
    · obtain ⟨v,hv⟩ := shrink h hs
      rw [eval_sub, ih S f w h, ih _ _ v hv, ← contract _ _ (h.2 a).1 (h.2 b).1 hs]
      have e := card_filter_add_card_filter_not (s := good S f T N)
        (fun x => value x (f a) = value x (f b))
      change _ + ((good S f T N).filter fun x => value x (f a) ≠ value x (f b)).card = _ at e
      omega
end Pack
