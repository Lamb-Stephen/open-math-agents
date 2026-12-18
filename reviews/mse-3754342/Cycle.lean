import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
namespace Decimal

def out (b x : ℕ) := 10*x/b%10
def A (a b : ℕ) : ℕ → ℕ
| 0 => a
| n+1 => 10*A a b n + out b (A a b n)

lemma same {b x y : ℕ} (hb : 0 < b) (h : x%b = y%b) :
    out b x = out b y := by
  have e (z : ℕ) : out b z = out b (z%b) := by
    unfold out
    have ez : 10*z = 10*(z%b)+b*(10*(z/b)) := by
      rw [mul_left_comm b 10,← Nat.left_distrib,Nat.mod_add_div]
    rw [ez,Nat.add_mul_div_left _ _ hb,Nat.add_mul_mod_self_left]
  rw [e x,e y,h]

lemma repeatState (a b : ℕ) (hb : 0 < b) :
    ∃ N p : ℕ, 0 < p ∧ N+p ≤ b ∧ ∀ n, N ≤ n →
      out b (A a b (n+p)) = out b (A a b n) := by
  let f : Fin (b+1) → Fin b := fun n => ⟨A a b n % b, Nat.mod_lt _ hb⟩
  have h : ¬ Function.Injective f := by
    intro e
    have := Fintype.card_le_of_injective f e
    simp at this
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,hxy,ne⟩ := h
  obtain ⟨N,M,lt,ub,eq⟩ : ∃ N M : ℕ, N < M ∧ M ≤ b ∧
      A a b M%b=A a b N%b := by
    have q := congrArg Fin.val hxy
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨x,y,l,by omega,q.symm⟩
    · exact ⟨y,x,l,by omega,q⟩
  refine ⟨N,M-N,by omega,by omega,?_⟩
  intro n hn
  apply same hb
  induction n,hn using Nat.le_induction with
  | base => rwa [show N+(M-N)=M by omega]
  | succ n hn ih =>
    rw [show n+1+(M-N)=n+(M-N)+1 by omega,A,A,same hb ih]
    exact Nat.ModEq.add (Nat.ModEq.mul_left 10 ih) (Nat.ModEq.refl _)
end Decimal
