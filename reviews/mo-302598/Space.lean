import Coefficients
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
namespace Molien
open Finset
noncomputable section

def expand (n : ℕ) : (↥(reps n) → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun w x := ∑ i : ↥(reps n), if x ∈ orbit i.val then w i else 0
  map_add' a b := by
    funext x
    simp only [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' a b := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

lemma read {n} (hn : n%2=1) (w : ↥(reps n) → ℂ) (i : ↥(reps n)) (x : E)
    (h : x ∈ orbit i.val) : expand n w x = w i := by
  change (∑ j : ↥(reps n), if x ∈ orbit j.val then w j else 0) = _
  rw [sum_eq_single i]
  · simp [h]
  · intro j _ e
    exact if_neg (fun b => e (Subtype.ext (distinct hn i.property j.property h b)))
  · simp

lemma zeroOutside (n) (w : ↥(reps n) → ℂ) (x : E)
    (h : x ∉ permitted n) : expand n w x = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (fun b => h (perm (mem_filter.mp i.property).1 b))

lemma inject {n} (hn : n%2=1) : Function.Injective (expand n) := by
  intro a b e
  funext i
  rw [← read hn a i _ (refl i.val),← read hn b i _ (refl i.val),e]

theorem basis {n} (hn : n%2=1) (f : E → ℂ) :
    Invariant n f ↔ f ∈ LinearMap.range (expand n) := by
  rw [criteria]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i => f i.val,?_⟩
    funext x
    by_cases h : x ∈ permitted n
    · obtain ⟨i,hg,g⟩ := exists_pick hn h
      rw [read hn _ ⟨i,hg⟩ x g]
      exact (b i x g).symm
    · rw [zeroOutside _ _ _ h,a _ h]
  · rintro ⟨w,rfl⟩
    refine ⟨zeroOutside n w,?_⟩
    intro x y hy
    by_cases h : x ∈ permitted n
    · obtain ⟨i,hg,g⟩ := exists_pick hn h
      have b : y ∈ orbit i := by rw [← orbit_eq g];exact hy
      rw [read hn w ⟨i,hg⟩ x g,read hn w ⟨i,hg⟩ y b]
    · rw [zeroOutside _ _ x h,zeroOutside _ _ y (fun z => h (perm z (flip hy)))]

theorem dimension {n} (hn : n%2=1) :
    Module.finrank ℂ (LinearMap.range (expand n)) = (reps n).card := by
  rw [← (LinearEquiv.ofInjective (expand n) (inject hn)).finrank_eq]
  simp
end
end Molien
