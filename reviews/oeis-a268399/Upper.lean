import Diagonal
import CatalanGF
namespace Below
open PowerSeries
noncomputable section

theorem eqn (k : ℕ) : diag k = Y^2*((if k=0 then 1 else 0) + X*(up k 1 - diag k)) := by
  have a := middle k
  have b : down k 1 = Y * diag k := descend (down k) Y cat (lo k) 0
  rw [b] at a
  linear_combination Y^2*a - diag k*cancel

theorem u0 : up 0 1 = diag 0 := by
  rw [hi0 0]
  unfold diag
  ring

theorem u1 : up 1 1 = diag 1 + 1*X^1*diag 0 := by
  rw [hi 0 0, hi0 1, hi0 0]
  unfold diag
  ring

theorem u2 : up 2 1 = diag 2 + 1*X^1*diag 1 + 2*X^2*diag 0 := by
  rw [hi 1 0, hi 0 1, hi 0 0, hi0 2, hi0 1, hi0 0]
  unfold diag
  ring

theorem u3 : up 3 1 = diag 3 + 1*X^1*diag 2 + 2*X^2*diag 1 + 5*X^3*diag 0 := by
  rw [hi 2 0, hi 1 1, hi 1 0, hi 0 2, hi 0 1, hi 0 0, hi0 3, hi0 2, hi0 1, hi0 0]
  unfold diag
  ring

theorem u4 : up 4 1 = diag 4 + 1*X^1*diag 3 + 2*X^2*diag 2 + 5*X^3*diag 1 + 14*X^4*diag 0 := by
  rw [hi 3 0, hi 2 1, hi 2 0, hi 1 2, hi 1 1, hi 1 0, hi 0 3, hi 0 2, hi 0 1, hi 0 0, hi0 4, hi0 3, hi0 2, hi0 1, hi0 0]
  unfold diag
  ring
end
end Below
