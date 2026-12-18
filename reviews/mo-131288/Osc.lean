import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Oscillation
open Metric Set
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [MetricSpace F]

def D (f : E → F) (x : E) (r : ℝ) := diam (f '' ball x r)
def Test (U : Set E) (f : E → F) (x : E) (r : ℝ) :=
  0 < r ∧ ball x (2*r) ⊆ U ∧ 0 < D f x r

def Doubles (U : Set E) (f : E → F) (M : ℝ) :=
  ∀ x r, Test U f x r → Bornology.IsBounded (f '' ball x (2*r)) ∧
    D f x (2*r) / D f x r ≤ M

def Adjacent (U : Set E) (f : E → F) (M : ℝ) :=
  ∀ x r, Test U f x r → ∀ z ∈ ball x r,
    Bornology.IsBounded (f '' ball z r) ∧ D f z r ≤ M * D f x r

def Witness (U : Set E) (f : E → F) (M : ℝ) :=
  ∀ x r, Test U f x r → ∀ y ∈ ball x (2*r),
    ∃ z ∈ ball x r, dist (f y) (f x) ≤ M * dist (f z) (f x)

variable {U : Set E} {f : E → F} {M : ℝ}

lemma adjacent (h : Doubles U f M) : Adjacent U f M := by
  intro x r ht z hz
  obtain ⟨hb,hd⟩ := h x r ht
  have sub : f '' ball z r ⊆ f '' ball x (2*r) := by
    apply image_mono
    intro y hy
    rw [mem_ball] at hz hy ⊢
    linarith [dist_triangle y z x]
  exact ⟨hb.subset sub,(diam_mono sub hb).trans ((div_le_iff₀ ht.2.2).mp hd)⟩

lemma center {x : E} {r : ℝ} (ht : Test U f x r)
    (h : ∀ y ∈ ball x (2*r), dist (f y) (f x) ≤ M * D f x r) :
    Bornology.IsBounded (f '' ball x (2*r)) ∧ D f x (2*r) / D f x r ≤ 2*M := by
  have a : 0 ≤ M * D f x r := by
    simpa using h x (mem_ball_self (by linarith [ht.1]))
  have b : ∀ y ∈ f '' ball x (2*r), ∀ z ∈ f '' ball x (2*r),
      dist y z ≤ 2*M * D f x r := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    linarith [h y hy,h z hz,dist_triangle (f y) (f x) (f z),dist_comm (f z) (f x)]
  exact ⟨isBounded_iff.mpr ⟨_,fun _ hy _ hz => b _ hy _ hz⟩,
    (div_le_iff₀ ht.2.2).mpr (diam_le_of_forall_dist_le (by linarith) b)⟩

variable [ns : NormedSpace ℝ E]

include ns in
lemma from_adjacent (h : Adjacent U f M) : Doubles U f (2*M) := by
  intro x r ht
  apply center ht
  intro y hy
  rw [mem_ball,dist_comm] at hy
  let z := midpoint ℝ x y
  have a : z ∈ ball x r := by
    rw [mem_ball,show z = midpoint ℝ x y from rfl,dist_midpoint_left]
    norm_num
    linarith
  have b : y ∈ ball z r := by
    rw [mem_ball,show z = midpoint ℝ x y from rfl,dist_right_midpoint]
    norm_num
    linarith
  have c : x ∈ ball z r := by rw [mem_ball,dist_comm];exact a
  obtain ⟨hb,hd⟩ := h x r ht z a
  exact (dist_le_diam_of_mem hb (mem_image_of_mem f b) (mem_image_of_mem f c)).trans hd

end
end Oscillation
