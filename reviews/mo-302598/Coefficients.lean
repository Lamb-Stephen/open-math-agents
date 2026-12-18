import Quotient
import Mathlib.Data.Complex.Basic
namespace Molien
open Finset
noncomputable section

-- f x is the coefficient of the monomial with exponent tuple x.
def Invariant (n : ℕ) (f : E → ℂ) :=
  (∀ x, total x ≠ 2*n → f x=0) ∧
  (∀ x, (-1:ℂ)^(x.1+x.2.1)*f x=f x) ∧
  (∀ x, (-1:ℂ)^(x.1+x.2.2.1)*f x=f x) ∧
  (∀ x, f (r x)=f x) ∧ (∀ x, f (s x)=f x)

lemma sign (m : ℕ) (z : ℂ) : (-1:ℂ)^m*z=z ↔ m%2=0 ∨ z=0 := by
  by_cases e : m%2=0
  · have q : (-1:ℂ)^m = 1 := by
      rw [show m=2*(m/2) by omega,pow_mul];norm_num
    simp [e,q]
  · have q : (-1:ℂ)^m = -1 := by
      rw [show m=2*(m/2)+1 by omega,pow_succ,pow_mul];norm_num
    rw [q,neg_one_mul,or_iff_right e]
    constructor
    · intro h
      have u : (2:ℂ)*z = 0 := by rw [two_mul];exact neg_eq_iff_add_eq_zero.mp h
      exact (mul_eq_zero.mp u).resolve_left (by norm_num)
    · rintro rfl;simp

theorem criteria (n : ℕ) (f : E → ℂ) :
    Invariant n f ↔
    (∀ x, x ∉ permitted n → f x=0) ∧ (∀ x, ∀ y ∈ orbit x, f y=f x) := by
  constructor
  · rintro ⟨d,a,b,c,g⟩
    constructor
    · intro x hx
      by_contra z
      have h := ((sign _ _).mp (a x)).resolve_right z
      have i := ((sign _ _).mp (b x)).resolve_right z
      have v : total x=2*n := by by_contra k;exact z (d x k)
      apply hx
      rw [perm_mem]
      refine ⟨v,?_⟩
      unfold total at v
      unfold same
      omega
    · intro x y hy
      simp only [orbit,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · rfl
      · exact c x
      · exact g x
      · exact (c (s x)).trans (g x)
  · rintro ⟨a,b⟩
    have u (x) (h : f x ≠ 0) : same x := (perm_mem.mp
      (show x ∈ permitted n by by_contra z;exact h (a x z))).2
    refine ⟨fun x hx => a x (fun z => hx (perm_mem.mp z).1),?_,?_,
      fun x => b x _ (by simp [orbit]),fun x => b x _ (by simp [orbit])⟩
    all_goals
      intro x
      rw [sign]
      by_cases h : f x=0
      · exact .inr h
      have q := u x h
      unfold same at q
      left;omega
end
end Molien
