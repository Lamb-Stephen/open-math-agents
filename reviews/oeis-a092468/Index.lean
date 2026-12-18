import Pair
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Ratio
open Finset
noncomputable section

def triples (n : ℕ) :=
  (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter
    (fun t => t.1+t.2.1+t.2.2=n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1)

def a (n : ℕ) : ℚ :=
  ∑ t ∈ triples n, ((n+2*t.2.2).factorial:ℚ) /
    (t.1.factorial*t.2.1.factorial*(3*t.2.2).factorial)

lemma fac {n k : ℕ} (h : k ≤ n) :
    (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

lemma index (n : ℕ) : (a n:ℝ) = A n := by
  change Rat.castHom ℝ (a n) = A n
  unfold a A part keep
  rw [map_sum]
  simp only [map_div₀,map_mul,map_natCast]
  simp only [← sum_filter]
  rw [sum_sigma']
  refine sum_bij' (fun t _ => ⟨t.1+t.2.1,t.2.1⟩)
    (fun p _ => (p.1-p.2,p.2,n-p.1)) ?_ ?_ ?_ ?_ ?_
  · intro t h
    simp only [triples,mem_filter,mem_product,mem_range] at h
    simp only [mem_sigma,mem_range,mem_filter]
    omega
  · intro p h
    simp only [mem_sigma,mem_range,mem_filter] at h
    simp only [triples,mem_filter,mem_product,mem_range]
    omega
  · rintro ⟨i,j,k⟩ h
    simp only [triples,mem_filter,mem_product,mem_range] at h
    change (i+j-j,j,n-(i+j)) = (i,j,k)
    rw [show i+j-j=i by omega,show n-(i+j)=k by omega]
  · rintro ⟨s,j⟩ h
    simp only [mem_sigma,mem_range,mem_filter] at h
    simp [show s-j+j=s by omega]
  · rintro ⟨i,j,k⟩ h
    simp only [triples,mem_filter,mem_product,mem_range] at h
    simp only [weight]
    rw [show 3*n-2*(i+j)=n+2*k by omega]
    have f := fac (show i+j ≤ n+2*k by omega)
    have g := fac (show j ≤ i+j by omega)
    rw [show n+2*k-(i+j)=3*k by omega] at f
    rw [show i+j-j=i by omega] at g
    apply (div_eq_iff (by positivity)).mpr
    rw [← f,← g]
    ring
end
end Ratio
