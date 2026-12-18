import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Adapted from open-math-agents, Apache-2.0. Statement #27254,
   proof #30816 by caa1982 shortened in #39679 by jacksundaynature.
   Replaced OMA wrappers by a reusable residual and a theorem on formula. -/
namespace Cube

def formula (n : ℕ) : ℤ :=
  if n = 2 then 4
  else 2 ^ (n - 2) * (n : ℤ) ^ 2 * (2 + 2 ^ (n - 1) - ((n - 1).choose ((n - 1) / 2) : ℤ))

def residual (f : ℕ → ℤ) (n : ℕ) : ℤ :=
    ((n : ℤ) - 1) * (3171347 * (n : ℤ) - 9561097) * f n +
      2 * (-22257061 * (n : ℤ) ^ 2 + 113080920 * (n : ℤ) - 124259984) * f (n - 1) +
      8 * (25480326 * (n : ℤ) ^ 2 - 186826067 * (n : ℤ) + 302663821) * f (n - 2) +
      16 * (-2142117 * (n : ℤ) ^ 2 + 189489004 * (n : ℤ) - 548366652) * f (n - 3) +
      64 * (-46156212 * (n : ℤ) ^ 2 + 185594099 * (n : ℤ) - 75953597) * f (n - 4) +
      1024 * (11001336 * (n : ℤ) ^ 2 - 74317052 * (n : ℤ) + 114909451) * f (n - 5) +
      1024 * (-17489828 * (n : ℤ) ^ 2 + 145166555 * (n : ℤ) - 279390145) * f (n - 6) +
      20480 * (530179 * (n : ℤ) - 1731202) * ((n : ℤ) - 6) * f (n - 7)

theorem algebra : ∀ n : ℕ, 10 ≤ n → residual formula n = 0 := by
  unfold residual
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have u (i : ℕ) : ((2*i+1) * (2*i).choose i : ℤ) = (2*i+1).choose i * (i+1) := by
    rw [← Nat.choose_symm_half]
    exact_mod_cast Nat.add_one_mul_choose_eq (2*i) i
  have q (i : ℕ) : ((2*i+2).choose (i+1) : ℤ) = 2 * (2*i+1).choose i := by
    rw [Nat.choose_succ_succ', Nat.choose_symm_half]
    push_cast
    ring
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · have u1 := u (i+1)
    have u2 := u (i+2)
    have u3 := u (i+3)
    have u4 := u (i+4)
    have q1 := q (i+1)
    have q2 := q (i+2)
    have q3 := q (i+3)
    simp [formula, mul_add, add_assoc, show ∀ c, (2*i+c)/2 = i + c/2 by omega] at *
    linear_combination 2^(2*i)*(-(173729054720*i^3+1193056829440*i^2+2568705146880*i+1755015413760)*u1 +(-486242156544*i^4-4874827268096*i^3-17950036320256*i^2-28861967073280*i-17142532505600)*q1 -(477862477824*i^3+4747462352896*i^2+15266704736256*i+15899392368640)*u2 +(-139180449792*i^4-2199068696576*i^3-12581378082816*i^2-31182826049536*i-28417313777664)*q2 -(-78364336128*i^3-586345582592*i^2-1084148621312*i-1411164160)*u3 +(65185247232*i^4+1046092226560*i^3+6249562319872*i^2+16455980731392*i+16093405016064)*q3 -(-12989837312*i^3-168771514368*i^2-723267908608*i-1020781347840)*u4)
  · have u2 := u (i+2)
    have u3 := u (i+3)
    have u4 := u (i+4)
    have q1 := q (i+1)
    have q2 := q (i+2)
    have q3 := q (i+3)
    have q4 := q (i+4)
    simp [formula, mul_add, add_assoc, show ∀ c, (2*i+c)/2 = i + c/2 by omega] at *
    linear_combination 2^(2*i+1)*((173729054720*i^4+1801108520960*i^3+6799359590400*i^2+11143465861120*i+6718696652800)*q1 -(-486242156544*i^3-4675138453504*i^2-14667206926336*i-15016242298880)*u2 +(477862477824*i^4+6754566832128*i^3+35414841241600*i^2+81743725899776*i+70164050288640)*q2 -(-139180449792*i^3-2181401976832*i^2-10495154358272*i-15919851151360)*u3 +(-78364336128*i^4-1147696521216*i^3-6110841034752*i^2-13825623588864*i-10920345108480)*q3 -(65185247232*i^3+837546647552*i^2+3540489022464*i+4918477931520)*u4 +(-12989837312*i^4-259700375552*i^3-1937191287808*i^2-6386031815680*i-7844275507200)*q4)

end Cube
