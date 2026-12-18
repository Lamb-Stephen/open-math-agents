import Separate
namespace Closing
open Matrix
variable {n m l : ℕ}

def send (a : ℝ) (S : Set (V n)) : Set (V n) :=
  {v | (0<a ∧ v ∈ S) ∨ (a<0 ∧ -v ∈ S)}

def fits (S : Set (V n)) (w : V n) := ∀ v ∈ S, test v w

lemma transfer (a : ℝ) (S : Set (V n)) (w : V n) :
    fits (send a S) w ↔ fits S (a • w) := by
  constructor
  · intro h v hv x
    rw [smul_dotProduct,smul_eq_mul,mul_left_comm]
    rcases lt_trichotomy 0 a with ha|rfl|ha
    · exact mul_nonneg ha.le (h v (.inl ⟨ha,hv⟩) x)
    · simp
    · have b := h (-v) (.inr ⟨ha,by simpa using hv⟩) x
      rw [neg_dotProduct,neg_mul] at b
      exact mul_nonneg_of_nonpos_of_nonpos ha.le (by linarith)
  · rintro h v (⟨ha,hv⟩ | ⟨ha,hv⟩) x
    · have b := h v hv x
      rw [smul_dotProduct,smul_eq_mul,mul_left_comm] at b
      exact nonneg_of_mul_nonneg_right b ha
    · have b := h (-v) hv x
      rw [neg_dotProduct,smul_dotProduct,smul_eq_mul,mul_left_comm,neg_mul,← neg_mul_eq_mul_neg,← neg_mul] at b
      exact nonneg_of_mul_nonneg_right b (neg_pos.mpr ha)

def collect (S : Fin m → Set (V n)) (a : V m) : Set (V n) :=
  {v | ∃ j, v ∈ send (a j) (S j)}

lemma collected (S : Fin m → Set (V n)) (a : V m) (w : V n) :
    fits (collect S a) w ↔ ∀ j, fits (S j) (a j • w) := by
  simp_rw [← transfer]
  constructor
  · exact fun h j v hv => h v ⟨j,hv⟩
  · rintro h v ⟨j,hj⟩
    exact h j v hj

noncomputable def outer (a : V m) (w : V n) : M m n := Matrix.of fun i j => a i * w j

lemma outer_test (A : M n m) (a : V m) (w : V n) :
    test (A *ᵥ a) w ↔ ∀ x : V n, 0 ≤ x ⬝ᵥ ((A * outer a w) *ᵥ x) := by
  have eq (x : V n) : outer a w *ᵥ x = (w ⬝ᵥ x) • a := by
    ext i
    change (∑ j, a i*w j*x j) = (∑ j, w j*x j) * a i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold test
  apply forall_congr'
  intro x
  rw [← mulVec_mulVec,eq,mulVec_smul,dotProduct_smul,smul_eq_mul,dotProduct_comm x,mul_comm]
end Closing
