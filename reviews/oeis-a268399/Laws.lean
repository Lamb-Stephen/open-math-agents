import Coeff
namespace Below
noncomputable section
set_option maxHeartbeats 1500000 in
theorem order3 (n : ℕ) (h : 7 ≤ n) :
    (-((n:ℚ)+2)*(641*(n:ℚ)-5292))*a n +
    (-641*(n:ℚ)^2-1681*(n:ℚ)+22692)*a (n-1) +
    (-4067*(n:ℚ)^2+10502*(n:ℚ)+80184)*a (n-2) +
    (6*(5629*(n:ℚ)-11668)*(2*(n:ℚ)-11))*a (n-3) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  rw [show k+7-1=k+6 by omega]
  rw [show k+7-2=k+5 by omega]
  rw [show k+7-3=k+4 by omega]
  have a0 := expansion (k+3)
  have a1 := expansion (k+2)
  have a2 := expansion (k+1)
  have a3 := expansion (k+0)
  have s0 := relation (k+8)
  have s1 := relation (k+7)
  have s2 := relation (k+6)
  have s3 := relation (k+5)
  have s4 := relation (k+4)
  have s5 := relation (k+3)
  have s6 := relation (k+2)
  push_cast at *
  let n : ℚ := k+7
  linear_combination
    (-(n+2)*(641*n-5292))/2 * a0 +
    (-641*n^2-1681*n+22692)/2 * a1 +
    (-4067*n^2+10502*n+80184)/2 * a2 +
    (6*(5629*n-11668)*(2*n-11))/2 * a3 +
    (641*n-5292)/2 * s0 +
    (1923*n-12108)/2 * s1 +
    (9836*n-62132)/2 * s2 +
    (193068-38261*n)/2 * s3 +
    (106008-26502*n)/2 * s4 +
    (146732-49799*n)/2 * s5 +
    (175020-84435*n)/2 * s6

set_option maxHeartbeats 1500000 in
theorem order2 (n : ℕ) (h : 6 ≤ n) :
    (((n:ℚ)+2)*(1023*(n:ℚ)^2-11311*(n:ℚ)+23730))*a n +
    (1023*(n:ℚ)^3+15038*(n:ℚ)^2-85751*(n:ℚ)+44490)*a (n-1) +
    (-10*(2*(n:ℚ)-9)*(1023*(n:ℚ)^2-2563*(n:ℚ)+1450))*a (n-2) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
  rw [show k+6-1=k+5 by omega]
  rw [show k+6-2=k+4 by omega]
  have a0 := expansion (k+2)
  have a1 := expansion (k+1)
  have a2 := expansion (k+0)
  have s0 := relation (k+7)
  have s1 := relation (k+6)
  have s2 := relation (k+5)
  have s3 := relation (k+4)
  have s4 := relation (k+3)
  have s5 := relation (k+2)
  push_cast at *
  let n : ℚ := k+6
  linear_combination
    ((n+2)*(1023*n^2-11311*n+23730))/2 * a0 +
    (1023*n^3+15038*n^2-85751*n+44490)/2 * a1 +
    (-10*(2*n-9)*(1023*n^2-2563*n+1450))/2 * a2 +
    (-1023*n^2+11311*n-23730)/2 * s0 +
    (-3069*n^2+12699*n+2970)/2 * s1 +
    (11253*n^2-65585*n+75758)/2 * s2 +
    (7161*n^2-39529*n+54138)/2 * s3 +
    (15345*n^2-71955*n+42300)/2 * s4 +
    (25575*n^2-64075*n+36250)/2 * s5
end
end Below
