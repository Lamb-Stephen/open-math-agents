import Square

namespace Coil
open Side

theorem binomial (s : Side) (r j : ℕ) (h : j ≤ r) :
    value (pos s r j) = r.choose j := by
  induction r generalizing j with
  | zero =>
    have z : j = 0 := by omega
    subst j
    have e : pos s 0 0 = (0,0) := by cases s <;> rfl
    rw [e,value,if_pos (by decide)]
    rfl
  | succ r ih =>
    rw [inward _ _ _ h]
    cases j with
    | zero => simp [ih _ (Nat.zero_le r)]
    | succ j =>
      rw [if_neg (by omega),Nat.add_sub_cancel,ih j (by omega),Nat.choose_succ_succ]
      split
      · next e => rw [ih _ e]
      · rw [Nat.choose_eq_zero_of_lt (show r < j+1 by omega)]

def idSide : Side → ℕ | east => 0 | north => 1 | west => 2 | south => 3

theorem read_pos (s : Side) (r j : ℕ) (hj : 0 < j) (h : j ≤ r+1) :
    stamp (pos s (r+1) j) = last r + 2*(idSide s*(r+1)+j) := by
  rw [stamp,on_ring _ _ _ h,Nat.add_sub_cancel]
  let z := 2*(idSide s*(r+1)+j)
  have l : 1 ≤ z := by unfold z; omega
  have u : z ≤ 8*(r+1) := by unfold z; cases s <;> simp only [idSide] <;> omega
  have eq : pos s (r+1) j = trace (r+1) z := by
    unfold z
    clear l u
    cases s <;> dsimp [trace,pos,idSide,rot] <;> repeat' split
    all_goals apply Prod.ext <;> dsimp only <;> omega
  rw [eq,trace_offset _ _ l u]

theorem block (s : Side) (r j : ℕ) (hj : 0 < j) (h : j ≤ r+1) :
    a (last r + 2*(idSide s*(r+1)+j)+1) = (r+1).choose j := by
  rw [← read_pos s r j hj h,a,Nat.add_sub_cancel,at_time,binomial _ _ _ h]

theorem first : a 1 = 1 := by
  have e : 1-1 = stamp (0,0) := rfl
  rw [a,e,at_time,value,if_pos (by decide)]

end Coil
