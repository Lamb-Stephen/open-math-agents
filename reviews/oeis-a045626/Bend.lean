import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Bend
noncomputable section
abbrev V := Fin 5 → ℝ
def B (v w : V) := 2*(v 1*w 1 + v 2*w 2 + v 3*w 3) - v 0*w 4 - v 4*w 0
theorem sym (x y : V) : B x y = B y x := by unfold B;ring
@[simp] theorem add (v w x : V) : B (v+w) x = B v x + B w x := by simp [B];ring
@[simp] theorem sub (v w x : V) : B (v-w) x = B v x - B w x := by simp [B];ring
@[simp] theorem mul (t : ℝ) (v x : V) : B (t • v) x = t * B v x := by simp [B];ring

structure Frame (a b c d e : V) : Prop where
  aa : B a a = 2
  bb : B b b = 2
  cc : B c c = 2
  dd : B d d = 2
  ee : B e e = 2
  ab : B a b = -2
  ac : B a c = -2
  ad : B a d = -2
  ae : B a e = -2
  bc : B b c = -2
  bd : B b d = -2
  be : B b e = -2
  cd : B c d = -2
  ce : B c e = -2
  de : B d e = -2

def scan (a b c d e : V) : V →ₗ[ℝ] V where
  toFun x := ![B x a,B x b,B x c,B x d,B x e]
  map_add' x y := by ext i;fin_cases i <;> simp
  map_smul' r x := by ext i;fin_cases i <;> simp


variable {a b c d e : V}

theorem separate (h : Frame a b c d e) : Function.Injective (scan a b c d e) := by
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  let s := (y 0 + y 1 + y 2 + y 3 + y 4)/12
  refine ⟨(y 0/4 - s) • a + (y 1/4 - s) • b + (y 2/4 - s) • c + (y 3/4 - s) • d + (y 4/4 - s) • e, ?_⟩
  funext i
  fin_cases i <;> simp [scan, h.aa, h.ab, h.ac, h.ad, h.ae, sym b a, h.bb, h.bc, h.bd, h.be, sym c a, sym c b, h.cc, h.cd, h.ce, sym d a, sym d b, sym d c, h.dd, h.de, sym e a, sym e b, sym e c, sym e d, h.ee,s] <;> ring

end
end Bend
