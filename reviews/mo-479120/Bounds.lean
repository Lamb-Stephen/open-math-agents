import Deviation
namespace Row
variable {h x : ℕ}

lemma lowerStays (hx : h < x) {t : ℕ} (hd : 2 ≤ d h x t)
    (hit : h+t+1 ≤ 2*d h x t) (T : ℕ) (ht : t ≤ T) : h+T+1 ≤ 2*d h x T := by
  induction T,ht using Nat.le_induction with
  | base => exact hit
  | succ T hT ih =>
    have a := inc hx T
    by_cases e : h+T+1 = 2*d h x T
    · have q := step hx T
      rw [e,Nat.gcd_eq_left (dvd_mul_left _ _)] at q
      have f := (monotone_nat_of_le_succ (inc hx)) hT
      omega
    · omega

lemma upperStays (c : ℕ) (hc : 0 < c) (b : x ≤ c*h) (t : ℕ) : a h x t ≤ c*(h+t) := by
  induction t with
  | zero => simpa [a] using b
  | succ t ih =>
    have v : (a h x t).gcd (h+t+1) ∣ c*(h+t+1)-a h x t :=
      Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) (Nat.gcd_dvd_left _ _)
    have p : 0 < c*(h+t+1)-a h x t := by rw [Nat.mul_succ];omega
    have q := Nat.le_of_dvd p v
    rw [a,← Nat.add_assoc]
    omega
end Row
