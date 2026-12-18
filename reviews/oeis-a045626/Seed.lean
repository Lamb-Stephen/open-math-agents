import Reflect
namespace Bend
noncomputable section
def v : ℕ → V
  | 0 => ![-1,0,0,0,1]
  | 1 => ![2,1,0,0,0]
  | 2 => ![3,0,2,0,1]
  | 3 => ![3,0,1,Real.sqrt 3,1]
  | 4 => ![5,2,3,Real.sqrt 3,3]
  | n+5 => nextV (v n) (v (n+1)) (v (n+2)) (v (n+3)) (v (n+4))

theorem frames (n : ℕ) : Frame (v n) (v (n+1)) (v (n+2)) (v (n+3)) (v (n+4)) := by
  induction n with
  | zero =>
    have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    constructor <;> simp [B,v] <;> nlinarith
  | succ n ih =>
    rw [show n.succ+4 = n+5 from rfl, v.eq_6]
    exact step ih
end
end Bend
