import Rigid
namespace Cube
variable {X Y : Mat ℝ} {t : ℝ}

lemma support {A : Mat ℤ} (ht : 0<t) (hu : t<1) (x : DS X) (y : DS Y)
    (h : mix t X Y = scaled A) (i j : I) (z : A i j = 0) : X i j = 0 := by
  have u := congrFun (congrFun h i) j
  simp only [mix,scaled,z,Int.cast_zero,zero_div] at u
  have a := mul_nonneg (sub_nonneg.mpr hu.le) (y.nn i j)
  by_contra b
  have := mul_pos ht (lt_of_le_of_ne (x.nn i j) (Ne.symm b))
  linarith

lemma single (ht : 0<t) (hu : t<1) (x : good X) (y : good Y)
    (h : mix t X Y = scaled M) : X = scaled M :=
  rigid x.1 (support ht hu x.1 y.1 h) (support ht hu x.2 y.2
    (by rw [← linear,h,transform]))

def Extreme (Z : Mat ℝ) := good Z ∧
  ∀ (X Y : Mat ℝ) (t : ℝ), 0<t → t<1 → good X → good Y →
    mix t X Y = Z → X = Z ∧ Y = Z

theorem vertex : Extreme (scaled M) := by
  refine ⟨feasible,?_⟩
  intro X Y t ht hu x y h
  refine ⟨single ht hu x y h, single (t:=1-t) (by linarith) (by linarith) y x ?_⟩
  rw [← h]
  funext i j
  unfold mix
  ring

end Cube
