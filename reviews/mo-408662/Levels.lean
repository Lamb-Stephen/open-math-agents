import Decreasing
import Spectrum
namespace Sampling
open Matrix Finset Polynomial
noncomputable section
def spectrum {m : ℕ} (n : ℕ) (c : ℕ → ℂ) (s : Fin m → ℝ) :=
  Antitone s ∧ (∀ i, 0 ≤ s i) ∧
  ((hankel n c)ᴴ * hankel n c).charpoly = ∏ i, (X - C ((s i ^ 2 : ℝ) : ℂ))

lemma sorted_spectrum {n m : ℕ} {c : ℕ → ℂ} {s : Fin m → ℝ} (p : ∀ i, 0 ≤ s i)
    (h : ((hankel n c)ᴴ * hankel n c).charpoly = ∏ i, (X - C ((s i ^ 2 : ℝ) : ℂ))) :
    spectrum n c (desc s) :=
  ⟨down s, fun i => p (perm s i), h.trans
    (Fintype.prod_equiv (perm s).symm _ _ (fun i => by simp [desc]))⟩

def old (c : ℕ → ℂ) (i : ℕ) := c (2*i+1)
def original (n : ℕ) (c : ℕ → ℂ) (ζ : ℂ) (i : Fin n) :=
    ‖transform n (old c) ((ζ^i.val)^2)‖
def left (n : ℕ) (c : ℕ → ℂ) (ζ : ℂ) (i : Fin n) := ‖transform (2*n) c (ζ^i.val)‖
def right (n : ℕ) (c : ℕ → ℂ) (ζ : ℂ) (i : Fin n) := ‖transform (2*n) c (-(ζ^i.val))‖
def fine (n : ℕ) (c : ℕ → ℂ) (ζ : ℂ) :=
  Fin.append (fun i => max (left n c ζ i) (right n c ζ i))
    (fun i => min (left n c ζ i) (right n c ζ i))
def padded {n : ℕ} (s : Fin n → ℝ) := Fin.append (fun i => 2*s i) (fun _ : Fin n => (0:ℝ))

lemma coarse {n : ℕ} (hn : 0<n) (c : ℕ → ℂ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*n)) :
    spectrum n (old c) (desc (original n c ζ)) := by
  apply sorted_spectrum (s := original n c ζ) (fun i => norm_nonneg _)
  rw [gram_spectrum n hn _ (ζ^2) (hz.pow (by omega) rfl)]
  apply prod_congr rfl
  intro i _
  rw [original,← pow_mul ζ 2 _,← pow_mul ζ _ 2,Nat.mul_comm 2]

lemma minus {n : ℕ} (hn : 0<n) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*n)) : ζ^n = -1 := by
  have u : (ζ^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,hz.pow_eq_one]
  rcases sq_eq_one_iff.mp u with h|h
  · have := hz.dvd_of_pow_eq_one _ h
    have := Nat.le_of_dvd hn this
    omega
  · exact h
end
end Sampling
