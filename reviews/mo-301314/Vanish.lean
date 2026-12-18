import Extrema
namespace Relu
open Finset
variable {m n r : ℕ}

def simple (u : V m) := (∀ i, 0 ≤ u i) ∧ ∀ i j, 0 < u i → 0 < u j → i=j

theorem identically (u : V m) : (∀ x, value u x = 0) ↔ simple u := by
  constructor
  · intro h
    let b : V m := fun _ => 1
    have hb : ∀ i, 0 ≤ b i := fun _ => zero_le_one
    obtain ⟨x,_,hx⟩ := range_hi u b hb
    obtain ⟨y,_,hy⟩ := range_lo u b hb
    rw [h] at hx hy
    constructor
    · intro i
      have t : max (-u i) 0 * b i ≤ loss u b :=
        single_le_sum (f:=fun i => max (-u i) 0 * b i)
          (fun j _ => mul_nonneg (le_max_right _ _) (hb j)) (mem_univ i)
      change max (-u i) 0 * 1 ≤ _ at t
      linarith [le_max_left (-u i) 0]
    · intro i j hi hj
      by_contra ne
      have pos (s : Finset (Fin m)) (l : Fin m) (hl : l ∈ s) (a : 0 < u l) :
          0 < gain u b s := by
        apply lt_of_lt_of_le _ (single_le_sum
          (f:=fun i => if i ∈ s then max (u i) 0 * b i else 0) _ (mem_univ l))
        · rw [if_pos hl,max_eq_left a.le]
          simpa [b] using a
        · intro k _
          split
          · exact mul_nonneg (le_max_right _ _) (hb k)
          · exact le_rfl
      have p : 0 < balance u b {i} := lt_min (pos _ i (by simp) hi) (pos _ j (by simp [Ne.symm ne]) hj)
      have z : balance u b {i} ≤ best u b := le_sup' _ (mem_univ _)
      linarith
  · rintro ⟨hu,h⟩ x
    have g (x : V m) (i : Fin m) : 0 ≤ u i * max (x i) 0 :=
      mul_nonneg (hu i) (le_max_right _ _)
    have nn (x : V m) : 0 ≤ side u x := sum_nonneg (fun i _ => g x i)
    have p (x : V m) (e : side u x ≠ 0) : ∃ i, 0 < u i ∧ 0 < x i := by
      by_contra! hn
      apply e
      apply sum_eq_zero
      intro i _
      by_cases a : 0 < u i
      · rw [max_eq_right (hn i a),mul_zero]
      · rw [le_antisymm (le_of_not_gt a) (hu i),zero_mul]
    unfold value
    by_cases a : side u x = 0
    · rw [a,min_eq_left (nn _),neg_zero]
    by_cases b : side u (-x) = 0
    · rw [b,min_eq_right (nn _),neg_zero]
    obtain ⟨i,hi,pi⟩ := p _ a
    obtain ⟨j,hj,pj⟩ := p _ b
    rw [Pi.neg_apply,← h i j hi hj] at pj
    linarith

theorem commute (U : M r m) (hn : 0 < n) :
    (∀ X : M m n, commutator U X = 0) ↔ ∀ i, simple (U i) := by
  constructor
  · intro h i
    apply (identically _).mp
    intro x
    let X : M m n := Matrix.of fun i _ => x i
    exact (entry U X i ⟨0,hn⟩).symm.trans (by rw [h];rfl)
  · intro h X
    ext i j
    rw [entry]
    exact (identically _).mpr (h i) _
end Relu
