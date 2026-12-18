import Modes
import Mathlib.Computability.Halting

namespace SeriesProblem
open Nat.Partrec Nat.Partrec.Code

def stopped (c : Code) (n : ℕ) : Bool := (evaln n c 0).isSome

theorem effective : Primrec fun a : Code × ℕ => stopped a.1 a.2 :=
  Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

def shift (c : Code) (m n : ℕ) : ℂ :=
  if m = 1 then (if stopped c n then 0 else 1) else 0

lemma simple (c : Code) (a : ℕ → ℂ) :
    Solves (shift c) a ↔ ∀ n, a n = if stopped c n then 0 else a (n+1) := by
  have S (n : ℕ) : HasSum (fun m => shift c m n * a (m+n))
      (if stopped c n then 0 else a (n+1)) := by
    apply (hasSum_ite_eq (1:ℕ) _).congr_fun
    intro m
    by_cases h : m = 1
    · subst m; simp [shift, Nat.add_comm 1, ite_mul]
    simp [shift,h]
  constructor
  · exact fun h n => (h n).unique (S n)
  · intro h n
    exact (h n).symm ▸ S n

def OnlyZero (c : Code) := ∀ a, Solves (shift c) a → a = 0

theorem iff_halts (c : Code) : OnlyZero c ↔ (c.eval 0).Dom := by
  constructor
  · intro h
    by_contra hne
    have H (n : ℕ) : stopped c n ≠ true := by
      intro he
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp he
      exact hne (Part.dom_iff_mem.mpr ⟨x,evaln_sound hx⟩)
    have he := h (fun _ => 1) ((simple _ _).mpr (fun n => by simp [H n]))
    simpa using congrFun he 0
  · intro hc a ha
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hc
    obtain ⟨t,ht⟩ := evaln_complete.mp hx
    have H := (simple _ _).mp ha
    suffices ∀ d n : ℕ, t ≤ n + d → a n = 0 by
      exact funext fun n => this t n (by omega)
    intro d
    induction d with
    | zero =>
      intro n hn
      have h : stopped c n = true := Option.isSome_iff_exists.mpr
        ⟨x,evaln_mono (show t ≤ n by omega) ht⟩
      rw [H n, if_pos h]
    | succ d ih =>
      intro n hn
      rw [H n, ih (n+1) (by omega), ite_self]

theorem undecidable : ¬ ComputablePred OnlyZero :=
  fun h => ComputablePred.halting_problem 0 (h.of_eq iff_halts)

end SeriesProblem
