import Law
namespace Cows

def err (k : ℕ) := a k - 7*a (k-1) + 18*a (k-2) - 20*a (k-3) + 6*a (k-4) +
  6*a (k-5) - 5*a (k-6) + a (k-7)

def residual (x y z : ℤ) :=
  1133*x^2 + 1232*x*y + 2662*x*z + 6161*x + 313*y^2 +
    1356*y*z + 3215*y + 1468*z^2 + 6952*z + 8164

set_option maxHeartbeats 1000000 in
theorem certificate (n : ℕ) :
    2*err (n+19) + residual (N n-1) (N (n+1)-1) (N (n+2)-1) = 0 := by
  let x := N n
  let y := N (n+1)
  let z := N (n+2)
  have e0 : N n = x := rfl
  have e1 : N (n+1) = y := rfl
  have e2 : N (n+2) = z := rfl
  have e3 : N (n+3) = 1*x + 0*y + 1*z := by
    rw [N.eq_4 n,e2,e0]; ring
  have e4 : N (n+4) = 1*x + 1*y + 1*z := by
    rw [N.eq_4 (n+1),e3,e1]; ring
  have e5 : N (n+5) = 1*x + 1*y + 2*z := by
    rw [N.eq_4 (n+2),e4,e2]; ring
  have e6 : N (n+6) = 2*x + 1*y + 3*z := by
    rw [N.eq_4 (n+3),e5,e3]; ring
  have e7 : N (n+7) = 3*x + 2*y + 4*z := by
    rw [N.eq_4 (n+4),e6,e4]; ring
  have e8 : N (n+8) = 4*x + 3*y + 6*z := by
    rw [N.eq_4 (n+5),e7,e5]; ring
  have e9 : N (n+9) = 6*x + 4*y + 9*z := by
    rw [N.eq_4 (n+6),e8,e6]; ring
  have e10 : N (n+10) = 9*x + 6*y + 13*z := by
    rw [N.eq_4 (n+7),e9,e7]; ring
  have e11 : N (n+11) = 13*x + 9*y + 19*z := by
    rw [N.eq_4 (n+8),e10,e8]; ring
  have e12 : N (n+12) = 19*x + 13*y + 28*z := by
    rw [N.eq_4 (n+9),e11,e9]; ring
  have e13 : N (n+13) = 28*x + 19*y + 41*z := by
    rw [N.eq_4 (n+10),e12,e10]; ring
  have e14 : N (n+14) = 41*x + 28*y + 60*z := by
    rw [N.eq_4 (n+11),e13,e11]; ring
  have e15 : N (n+15) = 60*x + 41*y + 88*z := by
    rw [N.eq_4 (n+12),e14,e12]; ring
  have e16 : N (n+16) = 88*x + 60*y + 129*z := by
    rw [N.eq_4 (n+13),e15,e13]; ring
  have e17 : N (n+17) = 129*x + 88*y + 189*z := by
    rw [N.eq_4 (n+14),e16,e14]; ring
  have e18 : N (n+18) = 189*x + 129*y + 277*z := by
    rw [N.eq_4 (n+15),e17,e15]; ring
  have e19 : N (n+19) = 277*x + 189*y + 406*z := by
    rw [N.eq_4 (n+16),e18,e16]; ring
  have h0 := formula (n+17)
  rw [e19,e17] at h0
  have h1 := formula (n+16)
  rw [e18,e16] at h1
  have h2 := formula (n+15)
  rw [e17,e15] at h2
  have h3 := formula (n+14)
  rw [e16,e14] at h3
  have h4 := formula (n+13)
  rw [e15,e13] at h4
  have h5 := formula (n+12)
  rw [e14,e12] at h5
  have h6 := formula (n+11)
  rw [e13,e11] at h6
  have h7 := formula (n+10)
  rw [e12,e10] at h7
  rw [e0,e1,e2]
  change 2*(a (n+19) - 7*a (n+18) + 18*a (n+17) - 20*a (n+16) +
    6*a (n+15) + 6*a (n+14) - 5*a (n+13) + a (n+12)) + _ = 0
  unfold residual
  push_cast at *
  linear_combination h0 - 7*h1 + 18*h2 - 20*h3 + 6*h4 + 6*h5 - 5*h6 + h7
end Cows
