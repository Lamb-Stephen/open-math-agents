import Kernel
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
namespace Below
open PowerSeries
noncomputable section

def Y : PS := mk fun n => (catalan n : ℚ)
theorem cat : Y = 1 + X*Y^2 := by
  ext n
  cases n with
  | zero => simp [Y]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,sq,coeff_mul]
    simp [Y,catalan_succ']

def S : PS := 1-2*X*Y

theorem radical : S^2 = 1-4*X := by
  unfold S
  linear_combination (-4*X)*cat

theorem branch : constantCoeff S = 1 := by simp [S]

theorem cancel : (1-X-X*Y)*Y^2 = 1 := by
  linear_combination (Y+1)*cat

end
end Below
