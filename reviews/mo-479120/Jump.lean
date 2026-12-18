import Deviation
namespace Row
variable {h x : ℕ}

lemma jump (hx : h < x) (t : ℕ) (hd : 3 ≤ d h x t) (ho : Odd (d h x t)) :
    ∃ j, 0 < j ∧ j ≤ d h x t ∧
      6*d h x t + 4*j ≤ 6*d h x (t+j) ∧ Odd (d h x (t+j)) := by
  let D := d h x t
  let n := h+t
  let P := fun j : ℕ => 0 < j ∧ 1 < Nat.gcd D (n+j)
  have dp : 0 < D := by unfold D;omega
  have ex : ∃ j, P j := by
    refine ⟨D - n%D, Nat.sub_pos_of_lt (Nat.mod_lt n dp),?_⟩
    have u : D ∣ n+(D-n%D) := by
      refine ⟨n/D+1,?_⟩
      rw [Nat.mul_succ]
      have := Nat.mod_add_div n D
      have := Nat.mod_lt n dp
      omega
    rw [Nat.gcd_eq_left u]
    exact lt_of_lt_of_le (by decide : 1 < 3) hd
  let j := Nat.find ex
  let g := D.gcd (n+j)
  have hj : 0 < j := (Nat.find_spec ex).1
  have hg : 1 < g := (Nat.find_spec ex).2
  have gd : g ∣ D := Nat.gcd_dvd_left _ _
  have gn : g ∣ n+j := Nat.gcd_dvd_right _ _
  have g3 : 3 ≤ g := by
    by_contra! b
    rw [show g=2 by omega] at gd
    change Odd D at ho
    rw [Nat.odd_iff] at ho
    omega
  have jg : j ≤ g := by
    by_contra! b
    have u : g ∣ n+(j-g) := by rw [← Nat.add_sub_assoc b.le]; exact Nat.dvd_sub gn (dvd_refl _)
    have w : P (j-g) := ⟨by omega,hg.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ dp) (Nat.dvd_gcd gd u))⟩
    have z : j ≤ j-g := Nat.find_min' ex w
    omega
  have same (i : ℕ) (hi : i < j) : d h x (t+i) = D := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step hx (t+i)
      rw [ih (by omega),show h+(t+i)+1 = n+(i+1) by unfold n;omega] at e
      have ng : ¬ P (i+1) := Nat.find_min ex hi
      unfold P at ng
      have := Nat.gcd_pos_of_pos_left (n+(i+1)) dp
      rw [← Nat.add_assoc]
      omega
  have z : t+(j-1)+1=t+j := by omega
  have b := step hx (t+(j-1))
  rw [z,same (j-1) (by omega),show h+(t+(j-1))+1 = n+j by unfold n;omega] at b
  change d h x (t+j)+1 = D+g at b
  refine ⟨j,hj,jg.trans (Nat.le_of_dvd dp gd),?_,?_⟩
  · change 6*D+4*j ≤ _
    omega
  · rw [← z]
    exact parity hx _ (Or.inr (by rw [same (j-1) (by omega)]; exact ho))
end Row
