import Chain
import Seed
namespace Bend
noncomputable section
def x (n : ℕ) := v n 0

theorem init : Initial x := by
  simp [Initial,x,v]

theorem law : Law x := by
  intro n
  unfold x
  rw [v.eq_6]
  rfl

theorem nz (n : ℕ) : v n 0 ≠ 0 := by
  cases n with
  | zero => simp [v]
  | succ n => exact (positive init law n).1.ne'

def model (n : ℕ) := readSphere (v n) (nz n)

theorem modelLift (n : ℕ) : lift (model n) = v n :=
  recover _ _ (frames n).aa

theorem exists_chain : Chain model := by
  constructor
  · have eq : bend model = x := by
      funext n
      exact congrFun (modelLift n) 0
    rw [eq]
    exact init
  · intro n
    rw [mutual_iff]
    simp only [modelLift]
    exact frames n
  · intro n h
    have r := congrArg lift h
    rw [modelLift,modelLift,v.eq_6] at r
    have u := back (frames n)
    rw [r,(frames n).aa] at u
    norm_num at u
end
end Bend
