import Span
namespace Narrow
open Polynomial

lemma outer (x : ℕ → ℤ) (h : StrictMono x) (f : ℤ → ℚ) (d : ℚ) (n : ℕ)
    (hf : ∀ j, j ≤ n+1 → 0 ≤ f (x j) ∧ f (x j) ≤ d) :
    ((x (n+1):ℚ)-x 0) * n.factorial * |dd x f (n+1) 0| ≤ 2^n * d := by
  have t : 0 < (x (n+1):ℚ)-x 0 := sub_pos.mpr (by exact_mod_cast h (Nat.succ_pos _))
  rw [dd,Nat.zero_add n,abs_div,abs_of_pos t,
    mul_comm ((x (n+1):ℚ)-x 0),mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ t.ne']
  cases n with
  | zero =>
    simp only [Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,dd]
    rw [abs_le]
    constructor <;> linarith [hf 0 (by omega),hf 1 (by omega)]
  | succ n =>
    have u := bound x h f d n 0 (fun j _ b => hf j (by omega))
    have v := bound x h f d n 1 (fun j _ b => hf j (by omega))
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : (0:ℚ) ≤ (n+1).factorial)).trans
    rw [pow_succ]
    linarith

theorem countBound (n count d : ℕ) (hc : n+1<count) (a : possible (n+1) count d) :
    (count-1)*n.factorial ≤ 2^n*d := by
  obtain ⟨P,e,s,hs,j⟩ := a
  obtain ⟨y,g,v⟩ := embed s (count-1) (by omega)
  let x := fun i => if i=0 then y 0 else y (i+(count-(n+2)))
  have h : StrictMono x := by
    intro i k hik
    unfold x
    split <;> split <;> first | omega | apply g;omega
  have b := outer x h (fun z => ((P.eval z:ℤ):ℚ)) d n (by
    intro i hi
    have r : x i ∈ s := by unfold x;split <;> apply v <;> omega
    obtain ⟨l,t⟩ := j _ r
    exact ⟨by exact_mod_cast l,by exact_mod_cast t⟩)
  rw [leading x h (n+1) 0 P e] at b
  have c : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro q;rw [q,natDegree_zero] at e;omega)
  have l : (1:ℚ) ≤ |(P.leadingCoeff:ℚ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |P.leadingCoeff| by have := abs_pos.mpr c;omega)
  have t : ((count-1:ℕ):ℚ) ≤ (x (n+1):ℚ)-x 0 := by
    have r := gap y g 0 (count-2)
    rw [Nat.zero_add,show count-2+1=count-1 by omega] at r
    unfold x
    rw [if_neg (by omega),if_pos rfl,show n+1+(count-(n+2))=count-1 by omega]
    convert r using 1
    exact_mod_cast (show count-1=count-2+1 by omega)
  have u := (mul_le_mul (mul_le_mul_of_nonneg_right t (by positivity : (0:ℚ) ≤ n.factorial))
    l zero_le_one (by have := le_trans (Nat.cast_nonneg _) t; positivity)).trans b
  rw [mul_one] at u
  exact_mod_cast u
end Narrow
