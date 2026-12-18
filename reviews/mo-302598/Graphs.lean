import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Stars
import Mathlib.Algebra.Module.NatInt
namespace Molien
open Finset
variable {v k : ℕ}
abbrev Graph (v : ℕ) := Fin v → Fin v → ℕ
def common (A : Graph v) (i j : Fin v) := ∑ z, A i z * A j z
structure SRG (A : Graph v) (k : ℕ) : Prop where
  nonempty : 0<v
  large : 2≤k
  simple : ∀ i j, A i j=0 ∨ A i j=1
  loopless : ∀ i, A i i=0
  symm : ∀ i j, A i j=A j i
  reg : ∀ i, ∑ j, A i j=k
  pair : ∀ i j, i≠j → common A i j = if A i j=1 then 1 else 2

def triangles (A : Graph v) := (∑ i, ∑ j, ∑ l, A i j*A j l*A l i)/6

lemma diagonal {A : Graph v} (h : SRG A k) (i : Fin v) : common A i i = k := by
  rw [← h.reg i]
  apply sum_congr rfl
  intro j _
  rcases h.simple i j with a|a <;> simp [a]

theorem vertices {A : Graph v} (h : SRG A k) : 2*v=k^2+2 := by
  let i : Fin v := ⟨0,h.nonempty⟩
  have u : ∑ j, common A i j = k*k := by
    unfold common
    rw [sum_comm]
    calc
      _ = ∑ l, A i l*k := by
        apply sum_congr rfl
        intro l _
        rw [← mul_sum]
        simp_rw [show ∀ j, A j l=A l j from fun j => h.symm j l]
        rw [h.reg]
      _ = _ := by rw [← sum_mul,h.reg]
  have f (j) : common A i j + A i j + (if i=j then 2 else 0) =
      2 + (if i=j then k else 0) := by
    by_cases e : i=j
    · subst j;rw [diagonal h,h.loopless];simp [add_comm]
    rw [h.pair i j e,if_neg e,if_neg e]
    rcases h.simple i j with a|a <;> simp [a]
  have t := sum_congr (show (univ : Finset (Fin v))=univ from rfl) (fun j _ => f j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,u,h.reg,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at t
  linarith

theorem triangleFormula {A : Graph v} (h : SRG A k) : triangles A = v*k/6 := by
  have u (i j) : (∑ l, A i j * A j l * A l i) = A i j := by
    simp_rw [mul_assoc, show ∀ l, A l i=A i l from fun l => h.symm l i]
    rw [← mul_sum]
    change A i j * common A j i = _
    rcases h.simple i j with e|e
    · simp [e]
    have z : j≠i := by intro a;subst j;rw [h.loopless] at e;omega
    rw [h.pair _ _ z,h.symm j i,e];simp
  unfold triangles
  simp_rw [u,h.reg]
  simp
end Molien
