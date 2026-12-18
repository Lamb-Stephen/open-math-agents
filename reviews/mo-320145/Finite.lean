import Span
namespace Narrow
open Polynomial Finset
noncomputable section

def candidates (d : ℕ) : ℕ → ℕ → Finset ℤ[X]
| 0, B => (Icc (-(B:ℤ)) B).image (fun t => C t)
| n+1, B => (Icc 0 (2*(d:ℤ))).biUnion fun a =>
    (Icc (-(B:ℤ)) B).biUnion fun c =>
      (candidates d n (2*B)).image fun Q => C c + (X-C a)*Q

lemma contains (n d B : ℕ) (P : ℤ[X]) (e : P.natDegree=n)
    (s : Finset ℤ) (g : n<s.card) (u : s ⊆ Icc 0 (2*(d:ℤ)))
    (h : ∀ z ∈ s, -(B:ℤ) ≤ P.eval z ∧ P.eval z ≤ B) :
    P ∈ candidates d n B := by
  induction n generalizing s P B with
  | zero =>
    obtain ⟨a,ha⟩ := card_pos.mp g
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp e
    rw [candidates]
    exact mem_image.mpr ⟨c,mem_Icc.mpr (by simpa using h a ha),rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    let Q := P /ₘ (X-C a)
    have eq : Q.natDegree = n := by
      unfold Q;rw [natDegree_divByMonic _ (monic_X_sub_C a),natDegree_X_sub_C,e];omega
    have f (z : ℤ) (hz : z ∈ s.erase a) : -((2*B:ℕ):ℤ) ≤ Q.eval z ∧ Q.eval z ≤ (2*B:ℕ) := by
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      have l := h z hz
      have r := h a ha
      have v := congrArg (eval z) (peel P a)
      simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at v
      have k : |z-a| * |Q.eval z| = |P.eval z-P.eval a| := by
        rw [← abs_mul]
        unfold Q
        congr 1;linarith
      have p : 1 ≤ |z-a| := by have := abs_pos.mpr (sub_ne_zero.mpr ne);omega
      have b := (le_mul_of_one_le_left (abs_nonneg (Q.eval z)) p).trans_eq k
      exact abs_le.mp (b.trans (abs_le.mpr (by omega)))
    rw [candidates]
    exact mem_biUnion.mpr ⟨a,u ha,mem_biUnion.mpr ⟨P.eval a,mem_Icc.mpr (h a ha),
      mem_image.mpr ⟨Q,ih _ Q eq (s.erase a) (by rw [card_erase_of_mem ha];omega)
        (Subset.trans (erase_subset _ _) u) f,peel P a⟩⟩⟩

def hits (P : ℤ[X]) (d : ℕ) :=
  (Icc 0 (2*(d:ℤ))).filter (fun z => 0 ≤ P.eval z ∧ P.eval z ≤ d)

def feasible (n count d : ℕ) :=
  ((candidates d n d).filter (fun P => P.natDegree = n ∧ count ≤ (hits P d).card)).Nonempty

theorem finiteTest {n count d : ℕ} (hn : 0<n) (hc : n<count) :
    feasible n count d ↔ possible n count d := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨_,e,h⟩ := mem_filter.mp hP
    obtain ⟨s,u,g⟩ := le_card_iff_exists_subset_card.mp h
    exact ⟨P,e,s,g,fun z hz => (mem_filter.mp (u hz)).2⟩
  · intro h
    obtain ⟨P,e,s,g,u,h⟩ := normalize hn hc h
    refine ⟨P,mem_filter.mpr ⟨contains n d d P e s (by omega) u ?_,e,?_⟩⟩
    · intro z hz
      have := h z hz
      omega
    · rw [← g]
      exact card_le_card (fun z hz => mem_filter.mpr ⟨u hz,h z hz⟩)
end
end Narrow
