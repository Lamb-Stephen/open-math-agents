import Residue
namespace Ratios

lemma impossible {b x y p r m : ℕ} (hb : 2 ≤ b) (hp : 0 < p) (hy : y < p)
    (he : p ≡ 1 [MOD x]) (hr : 0 < r) (hs : b*r < x) (hz : y ≡ r [MOD x])
    (a : b*m ≤ (b-1)*p) : (y : ZMod p) ≠ (m:ZMod p) * x := by
  intro h
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at h
  let q := m*x/p
  have eq : m*x = q*p+y := by
    have e := Nat.div_add_mod (m*x) p
    change y % p = m*x % p at h
    rw [Nat.mod_eq_of_lt hy] at h
    unfold q
    rw [mul_comm _ p,h]
    exact e.symm
  have g : b*q ≤ (b-1)*x := by
    apply Nat.le_of_mul_le_mul_right _ hp
    have d := Nat.mul_le_mul_right x a
    have z := Nat.mul_le_mul_left b (show q*p ≤ m*x by omega)
    linarith
  have t : q+r < x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_add]
    rw [Nat.sub_mul,one_mul] at g
    have := Nat.mul_le_mul_right x (show 1≤b by omega)
    rw [one_mul] at this
    omega
  have z : q+r ≡ 0 [MOD x] := by
    have k := (he.mul_left q).add hz
    rw [mul_one,← eq] at k
    exact k.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
  have := z.eq_of_lt_of_lt t (by omega)
  exact (Nat.ne_of_gt (Nat.add_pos_right q hr)) this
end Ratios
