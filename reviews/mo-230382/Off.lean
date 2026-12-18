import Central
namespace Split
open Nat

lemma odd_pair (a b j k : ℕ) :
    (2*(a+1)).choose j * (2*b+1).choose k ≤ centralBinom (a+b+1) := by
  refine (Nat.mul_le_mul (choose_le_middle j _) (choose_le_middle k _)).trans ?_
  rw [show 2*(a+1)/2=a+1 by omega,show (2*b+1)/2=b by omega]
  change centralBinom (a+1) * _ ≤ _
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  rw [mul_left_comm, double_odd]
  exact ends a b

lemma odd {m n r : ℕ} (hm : 0<m) (hn : 0<n) (sz : m+n=2*r+1) (j k : ℕ) :
    m.choose j * n.choose k ≤ (m+n-1).choose r := by
  rw [show m+n-1=2*r by omega]
  change _ ≤ centralBinom r
  by_cases e : m%2=0
  · have a := odd_pair (m/2-1) (n/2) j k
    rwa [show 2*(m/2-1+1)=m by omega,show 2*(n/2)+1=n by omega,
      show m/2-1+n/2+1=r by omega] at a
  · have a := odd_pair (n/2-1) (m/2) k j
    rwa [show 2*(n/2-1+1)=n by omega,show 2*(m/2)+1=m by omega,
      show n/2-1+m/2+1=r by omega,mul_comm] at a

lemma below {m n : ℕ} (hm : 0<m) (hn : 0<n) (j k : ℕ)
    (h : 2*(j+k)<m+n) : m.choose j*n.choose k ≤ (m+n-1).choose (j+k) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    by_cases eq : m+1+n=2*(j+k)+1
    · exact odd hm hn eq j k
    cases j with
    | zero =>
      rw [choose_zero_right,one_mul,zero_add]
      exact choose_le_choose k (by omega)
    | succ j =>
      by_cases z : m=0
      · subst m
        cases j with
        | zero =>
          rw [choose_self,one_mul,show 0+1+n-1=n by omega,show 1+k=k+1 by omega]
          exact choose_le_succ_of_lt_half_left (by omega)
        | succ j =>
          rw [choose_eq_zero_of_lt (show 1<j+1+1 by omega),zero_mul]
          omega
      rw [choose_succ_succ,add_mul,show m+1+n-1=m+n by omega,
        show j.succ+k=j+k+1 by omega]
      apply le_trans (Nat.add_le_add (ih (by omega) j (by omega))
        (ih (by omega) (j+1) (by omega)))
      rw [show j+1+k=j+k+1 by omega,← choose_succ_succ',show m+n-1+1=m+n by omega]
end Split
