import Bend
namespace Bend
noncomputable section
@[ext] structure Sphere where
  r : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  nz : r ≠ 0

def Touch (p q : Sphere) : Prop :=
  (p.x-q.x)^2+(p.y-q.y)^2+(p.z-q.z)^2 = (p.r+q.r)^2

def lift (p : Sphere) : V :=
  ![1/p.r,p.x/p.r,p.y/p.r,p.z/p.r,(p.x^2+p.y^2+p.z^2-p.r^2)/p.r]

theorem unit (p : Sphere) : B (lift p) (lift p) = 2 := by
  simp [B,lift]
  field_simp [p.nz]
  ring

theorem contact (p q : Sphere) : B (lift p) (lift q) = -2 ↔ Touch p q := by
  simp [B,lift,Touch]
  field_simp [p.nz,q.nz]
  constructor <;> intro h <;> linarith

def readSphere (v : V) (h : v 0 ≠ 0) : Sphere :=
  ⟨1/v 0,v 1/v 0,v 2/v 0,v 3/v 0,one_div_ne_zero h⟩

theorem recover (v : V) (h : v 0 ≠ 0) (u : B v v = 2) :
    lift (readSphere v h) = v := by
  funext i
  fin_cases i <;> simp [lift,readSphere] <;> field_simp
  unfold B at u
  linarith

theorem inject : Function.Injective lift := by
  intro p q h
  have r : p.r = q.r := by simpa [lift] using congrFun h 0
  apply Sphere.ext r
  · have w := congrFun h 1
    simp [lift,r] at w
    exact (div_left_inj' q.nz).mp w
  · have w := congrFun h 2
    simp [lift,r] at w
    exact (div_left_inj' q.nz).mp w
  · have w := congrFun h 3
    simp [lift,r] at w
    exact (div_left_inj' q.nz).mp w
end
end Bend
