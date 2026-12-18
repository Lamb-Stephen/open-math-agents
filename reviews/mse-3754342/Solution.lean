import Test
import Machine
import Limit
namespace Decimal
open Filter Topology
noncomputable section

theorem numerator (a b : ℕ) (hb : 0 < b) :
    ∃ q : ℚ, Tendsto (num a b) atTop (𝓝 (q:ℝ)) ∧
      Tendsto (fun n => num a b n/b) atTop (𝓝 ((↑(q/b:ℚ)):ℝ)) := by
  obtain ⟨q,t⟩ := rational a b hb
  refine ⟨q,t,?_⟩
  push_cast
  exact t.div_const _

theorem counterexample :
    (0 < (16:ℕ) ∧ (16:ℕ) < 17 ∧ Nat.Coprime 16 17) ∧
    (∀ n, digit (16/den 16 17 n) (n+1) = 9) ∧
    Tendsto (den 16 17) atTop (𝓝 (18:ℝ)) ∧
    Tendsto (fun n => 16/den 16 17 n) atTop (𝓝 (8/9:ℝ)) := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n
    have e := formula 2 (by decide) (by decide) n
    have f := nines 2 (by decide) (by decide) n
    norm_num at e f
    rw [e]
    exact f
  · have t := (test 16 17 18 1 3 (by decide) (by decide) (by decide) (by decide) |>.mpr
      ((checked _ _ _ _ _).mp (by decide +kernel)))
    simpa using t
  · simpa using denominator 2 (by decide) (by decide)

theorem main (a b u v N : ℕ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (big : 10*a*v^2 < 10^N) :
    Tendsto (fun n => (a:ℝ)/den a b n) atTop (𝓝 ((a:ℝ)*v/u)) ↔
      check a b u v N = true := by
  rw [checked,← test a b u v N hb hu hv big]
  obtain ⟨x,t,h⟩ := existsLimit a b
  have xp : 0 < x := by
    have e := (h 0).1
    rw [den] at e
    exact lt_of_lt_of_le (by positivity) e
  have l : Tendsto (fun n => (a:ℝ)/den a b n) atTop (𝓝 (a/x)) :=
    tendsto_const_nhds.div t xp.ne'
  constructor
  · intro hq
    have eq := tendsto_nhds_unique l hq
    have p : x = (u:ℝ)/v := by
      field_simp at eq ⊢
      linarith
    rwa [← p]
  · intro hd
    have p := tendsto_nhds_unique t hd
    rw [p,div_div_eq_mul_div] at l
    exact l
#print axioms Decimal.repeats
#print axioms Decimal.numerator
#print axioms Decimal.counterexample
#print axioms Decimal.main
end
end Decimal
