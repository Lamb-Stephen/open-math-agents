import AllInputs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Interval
namespace Narrow
open Polynomial Finset

lemma peel (P : ℤ[X]) (a : ℤ) :
    C (P.eval a) + (X-C a)*(P /ₘ (X-C a)) = P := by
  rw [← modByMonic_X_sub_C_eq_C_eval];exact modByMonic_add_div _ _

lemma far {P : ℤ[X]} {d : ℕ} {a b : ℤ}
    (ha : 0 ≤ P.eval a ∧ P.eval a ≤ d) (hb : 0 ≤ P.eval b ∧ P.eval b ≤ d)
    (h : (d:ℤ) < b - a) : P.eval b = P.eval a := by
  have z := congrArg (eval b) (peel P a)
  simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at z
  have t : b-a ∣ P.eval b-P.eval a := ⟨_,show _ = (b-a)*(P /ₘ (X-C a)).eval b by linarith⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs t (by omega))

lemma spanBound {P : ℤ[X]} {s : Finset ℤ} {d : ℕ}
    (hp : 0 < P.natDegree) (hs : P.natDegree < s.card)
    (h : ∀ z ∈ s, 0 ≤ P.eval z ∧ P.eval z ≤ d) (a b : ℤ) (ha : a ∈ s) (hb : b ∈ s) :
    b - a ≤ 2*(d:ℤ) := by
  by_contra! g
  have u := far (h a ha) (h b hb) (by omega)
  let Q := P - C (P.eval a)
  have e : Q.natDegree = P.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C];exact hp)
  have q : Q ≠ 0 := ne_zero_of_natDegree_gt (by rw [e];exact hp)
  have sub : s ⊆ Q.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots q,IsRoot.def]
    unfold Q
    rw [eval_sub,eval_C,sub_eq_zero]
    by_cases p : (d:ℤ) < z-a
    · exact far (h a ha) (h z hz) p
    · exact (far (h z hz) (h b hb) (by omega)).symm.trans u
  have t := (card_le_card sub).trans (Q.roots.toFinset_card_le.trans Q.card_roots')
  omega

def possible (n count d : ℕ) := ∃ P : ℤ[X], P.natDegree=n ∧
    ∃ s : Finset ℤ, s.card = count ∧ ∀ z ∈ s, 0 ≤ P.eval z ∧ P.eval z ≤ d

lemma normalize {n count d : ℕ} (hn : 0<n) (hc : n<count) (h : possible n count d) :
    ∃ P : ℤ[X], P.natDegree=n ∧ ∃ s : Finset ℤ, s.card=count ∧
      s ⊆ Icc 0 (2*(d:ℤ)) ∧ ∀ z ∈ s, 0 ≤ P.eval z ∧ P.eval z ≤ d := by
  obtain ⟨P,e,s,g,h⟩ := h
  have z : s.Nonempty := card_pos.mp (by omega)
  let a := s.min' z
  have ha : a ∈ s := min'_mem _ _
  refine ⟨P.comp (X+C a),by rw [natDegree_comp,natDegree_X_add_C,e,mul_one],
    s.image (fun x => x-a),?_,?_,?_⟩
  · exact (card_image_of_injective s (by intro i j h;dsimp at h;omega)).trans g
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨sub_nonneg.mpr (min'_le _ _ hx),spanBound (by omega) (by omega) h a x ha hx⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
    exact h _ hx
end Narrow
