import State
import Mathlib.Data.Fintype.Prod
namespace Decimal
open Filter Topology

lemma pump (a b u v N : ℕ) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (big : 10*a*v^2 < 10^N) (h : ∀ n ≤ N+u*(v+1), ok a b u v n) :
    ∀ n, ok a b u v n := by
  let M := u*(v+1)
  let f : Fin (M+1) → Fin u × Fin (v+1) := fun i =>
    (⟨10^(N+i.val)%u,Nat.mod_lt _ hu⟩,
      ⟨(Z a b u v (N+i.val)).toNat,by
        have e := (h (N+i.val) (by unfold M at *;omega)).2
        omega⟩)
  have bad : ¬ Function.Injective f := by
    intro e
    have := Fintype.card_le_of_injective f e
    simp [M] at this
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,ne⟩ := bad
  obtain ⟨x,y,lt,same⟩ : ∃ x y : Fin (M+1), x < y ∧ f x = f y := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,eq⟩
    · exact ⟨j,i,l,eq.symm⟩
  let r := N+x.val
  let s := N+y.val
  have hr : N ≤ r := by unfold r; omega
  have hs : s ≤ N+u*(v+1) := by unfold s;change N+y.val ≤ N+M;omega
  have rs : r < s := by unfold r s; omega
  have ez : Z a b u v r = Z a b u v s := by
    have e : (Z a b u v r).toNat = (Z a b u v s).toNat :=
      congrArg (fun t => t.2.val) same
    have p := (h r (by omega)).1
    have q := (h s hs).1
    omega
  have et : 10^r%u=10^s%u := congrArg (fun t => t.1.val) same
  have large (n : ℕ) (hn : N ≤ n) : 10*a*v^2 < 10^n :=
    big.trans_le (Nat.pow_le_pow_right (by decide) hn)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases c : n ≤ N+u*(v+1)
    · exact h n c
    have e (k : ℕ) (hk : s+k ≤ n) :
        Z a b u v (r+k) = Z a b u v (s+k) ∧ 10^(r+k)%u=10^(s+k)%u := by
      induction k with
      | zero => exact ⟨ez,et⟩
      | succ k ihk =>
        have prev := ihk (by omega)
        exact nextState a b u v (r+k) (s+k) hb hu hv (large _ (by omega))
          (large _ (by omega)) (ih _ (by omega)) (ih _ (by omega)) prev.1 prev.2
    have g := (e (n-s) (by omega)).1
    rw [show s+(n-s)=n by omega] at g
    unfold ok
    rw [← g]
    exact ih (r+(n-s)) (by omega)

theorem test (a b u v N : ℕ) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (big : 10*a*v^2 < 10^N) :
    Tendsto (den a b) atTop (𝓝 ((u:ℝ)/v)) ↔ ∀ n ≤ N+u*(v+1), ok a b u v n := by
  obtain ⟨x,t,wx⟩ := existsLimit a b
  constructor
  · intro e n _
    rw [window a b u v n hv,← tendsto_nhds_unique t e]
    exact wx n
  · intro h
    have z : Tendsto (fun n : ℕ => (1:ℝ)/10^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have t' := t.add z
    rw [add_zero] at t'
    have w (n : ℕ) := (window a b u v n hv).mp (pump a b u v N hb hu hv big h n)
    have e : x = (u:ℝ)/v := le_antisymm (le_of_tendsto t (Eventually.of_forall fun n => (w n).1))
      (ge_of_tendsto t' (Eventually.of_forall fun n => (w n).2))
    rwa [← e]
end Decimal
