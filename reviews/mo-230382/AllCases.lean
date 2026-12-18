import Off
namespace Split
open Nat

lemma even_pair {m n r : ℕ} (hm : 2≤m) (hn : 0<n) (sz : m+n=2*r) (j k : ℕ) :
    m.choose j * n.choose k ≤ 2*(m+n-2).choose (r-1) := by
  have h : ∀ i, (m-1).choose i * n.choose k ≤ (m+n-2).choose (r-1) := by
    intro i
    rw [show m+n-2=m-1+n-1 by omega]
    exact odd (by omega) hn (by omega) i k
  cases j with
  | zero =>
    have b := h 0
    simp at b ⊢
    omega
  | succ j =>
    have u : m.choose (j+1) = (m-1).choose j+(m-1).choose (j+1) := by
      rw [← choose_succ_succ',Nat.sub_add_cancel (by omega)]
    rw [u,add_mul,two_mul]
    exact Nat.add_le_add (h _) (h _)

def answer (N r : ℕ) :=
  if 2*r<N then (N-1).choose r
  else if N<2*r then (N-1).choose (r-1)
  else 2*(N-2).choose (r-1)

theorem upper {m n : ℕ} (hm : 0<m) (hn : 0<n) (j k : ℕ) :
    m.choose j * n.choose k ≤ answer (m+n) (j+k) := by
  by_cases a : m<j
  · rw [choose_eq_zero_of_lt a,zero_mul];omega
  by_cases b : n<k
  · rw [choose_eq_zero_of_lt b,mul_zero];omega
  unfold answer
  split
  · next h => exact below hm hn j k h
  split
  · have z := below hm hn (m-j) (n-k) (by omega)
    rw [choose_symm (by omega : j≤m),choose_symm (by omega : k≤n)] at z
    rw [← choose_symm (show j+k-1≤m+n-1 by omega),
        show m+n-1-(j+k-1)=m-j+(n-k) by omega]
    exact z
  · by_cases h : 2≤m
    · exact even_pair h hn (by omega) j k
    by_cases l : 2≤n
    · rw [mul_comm,Nat.add_comm m n]
      exact even_pair l hm (by omega) k j
    rw [show m=1 by omega,show n=1 by omega,show j+k-1=0 by omega]
    have u : j=0 ∨ j=1 := by omega
    have v : k=0 ∨ k=1 := by omega
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> decide
end Split
