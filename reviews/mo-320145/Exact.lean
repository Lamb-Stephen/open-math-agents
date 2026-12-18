import AllInputs
import Evaluate
namespace Narrow
open Polynomial Finset

theorem exactWidth (e : ℕ) :
    IsLeast {d : ℕ | fits (2^e) d} (width (2^e)) := by
  constructor
  · refine ⟨P _,degP e,(range (2^e+1)).image (fun i : ℕ => (i:ℤ)),?_,?_⟩
    · rw [card_image_of_injective _ Nat.cast_injective,card_range]
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      rcases values e m (Nat.le_of_lt_succ (mem_range.mp hm)) with a|a <;>
        rw [a] <;> omega
  · intro d hd
    have a := lower (2^e) d hd (by positivity)
    rw [← width_eq e,mul_comm (width _)] at a
    exact Nat.le_of_mul_le_mul_left a (by positivity)
end Narrow
