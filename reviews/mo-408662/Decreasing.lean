import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
namespace Sampling
open Finset
noncomputable section
variable {n : ℕ}

def perm (f : Fin n → ℝ) := Tuple.sort (fun i => -f i)
def desc (f : Fin n → ℝ) := f ∘ perm f

lemma down (f : Fin n → ℝ) : Antitone (desc f) := by
  intro i j h
  have a := Tuple.monotone_sort (fun i => -f i) h
  exact neg_le_neg_iff.mp a

lemma compare {f g : Fin n → ℝ} {R : ℝ} (h : ∀ i, f i ≤ g i + R) (k : Fin n) :
    desc f k ≤ desc g k + R := by
  by_contra! bad
  let e := (perm f).trans (perm g).symm
  have le : (Iic k).card ≤ (Iio k).card := by
    refine card_le_card_of_injOn e ?_ e.injective.injOn
    intro i hi
    apply mem_Iio.mpr
    by_contra! hki
    have u := down f (mem_Iic.mp hi)
    have v := down g hki
    have q : desc g (e i) = g (perm f i) := by simp [desc,e]
    have r : desc f i = f (perm f i) := rfl
    rw [q] at v
    rw [r] at u
    linarith [h (perm f i)]
  simp at le

lemma stable {f g : Fin n → ℝ} {R : ℝ} (h : ∀ i, |f i - g i| ≤ R) (k : Fin n) :
    |desc f k - desc g k| ≤ R := by
  have a : desc f k ≤ desc g k + R := compare (fun i => by linarith [(abs_le.mp (h i)).2]) k
  have b : desc g k ≤ desc f k + R := compare (fun i => by linarith [(abs_le.mp (h i)).1]) k
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end
end Sampling
