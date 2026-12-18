import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Smooth
open Finset
def clean (S : Finset ℕ) (x : ℕ) :=
  (Icc 1 x).filter (fun i => ∀ p ∈ S, ¬ p ∣ i)
def primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

lemma sieve_step {S : Finset ℕ} (hs : primes S) {p : ℕ} (hp : p.Prime)
    (out : p ∉ S) (x : ℕ) :
    (clean (insert p S) x).card + (clean S (x/p)).card = (clean S x).card := by
  have pos := hp.pos
  have m (i : ℕ) : i ∈ clean S x ↔ 1 ≤ i ∧ i ≤ x ∧ ∀ q ∈ S, ¬ q ∣ i := by
    simp [clean,and_assoc]
  have sub : clean (insert p S) x = (clean S x).filter (fun i => ¬ p ∣ i) := by
    ext; simp [clean,and_assoc,and_left_comm,and_comm]
  have eq : (clean S (x/p)).card = ((clean S x).filter (fun i => p ∣ i)).card := by
    apply card_bij (fun i _ => p*i)
    · intro i hi
      obtain ⟨⟨a,b⟩,c⟩ := (show (1 ≤ i ∧ i ≤ x/p) ∧ _ from
        ⟨mem_Icc.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
      refine mem_filter.mpr ⟨(m _).mpr ⟨Nat.mul_pos pos a,
        by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le pos).mp b,?_⟩,dvd_mul_right _ _⟩
      intro q hq dv
      rcases (hs q hq).dvd_mul.mp dv with e|e
      · have r := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp e
        exact out (r ▸ hq)
      · exact c q hq e
    · intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left pos e
    · intro i hi
      obtain ⟨h,⟨a,rfl⟩⟩ := mem_filter.mp hi
      obtain ⟨u,v,w⟩ := (m _).mp h
      exact ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left u,
        (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])⟩,
        fun q hq dv => w q hq (dvd_mul_of_dvd_right dv _)⟩,rfl⟩
  rw [sub,eq,add_comm,card_filter_add_card_filter_not]
end Smooth
