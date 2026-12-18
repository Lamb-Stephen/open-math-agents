import Lower
import Mathlib.Data.Finset.Sort
namespace Narrow
open Polynomial Finset

lemma embed (s : Finset ℤ) (n : ℕ) (hs : s.card = n+1) :
    ∃ x : ℕ → ℤ, StrictMono x ∧ ∀ j, j ≤ n → x j ∈ s := by
  let f := s.orderEmbOfFin hs
  let x := fun j : ℕ => if h : j ≤ n then f ⟨j,by omega⟩
    else f (Fin.last n) + j - n
  refine ⟨x,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro j
    unfold x
    split
    · next h =>
      split
      · apply f.strictMono;exact Nat.lt_succ_self _
      · have z : j = n := by omega
        subst j
        change f (Fin.last n) < _
        omega
    · split <;> omega
  · intro j hj
    unfold x;rw [dif_pos hj]
    exact s.orderEmbOfFin_mem _ _

def fits (n d : ℕ) : Prop := ∃ P : ℤ[X], P.natDegree = n ∧
    ∃ s : Finset ℤ, s.card = n+1 ∧ ∀ z ∈ s, 0 ≤ P.eval z ∧ P.eval z ≤ d

theorem lower (n d : ℕ) (h : fits n d) (hn : 0 < n) : n.factorial ≤ 2^(n-1)*d := by
  obtain ⟨P,e,s,hs,u⟩ := h
  obtain ⟨x,g,v⟩ := embed s n hs
  have c : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro q;rw [q,natDegree_zero] at e;omega)
  have a : (1:ℤ) ≤ |P.leadingCoeff| := by
    have := abs_pos.mpr c
    omega
  have b := bound x g (fun z => ((P.eval z:ℤ):ℚ)) d (n-1) 0 (by
    intro j _ hj
    obtain ⟨l,t⟩ := u (x j) (v j (by omega))
    exact ⟨by exact_mod_cast l, by exact_mod_cast t⟩)
  rw [Nat.sub_add_cancel hn,leading _ g n 0 P e] at b
  have z : (1:ℚ) ≤ |(P.leadingCoeff:ℚ)| := by exact_mod_cast a
  have w := (le_mul_of_one_le_right (by positivity : 0 ≤ (n.factorial:ℚ)) z).trans b
  exact_mod_cast w
end Narrow
