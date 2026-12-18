import Detour
namespace Routes
open Finset MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def routes (t : ℕ) : Finset (Finset ℕ) := {{0},Icc 1 t}
lemma present (t : ℕ) : ({0} : Finset ℕ) ∈ routes t := by simp [routes]
lemma connected (t : ℕ) : (routes t).Nonempty := ⟨_,present t⟩

def param (p : ℝ) (e : ℕ) : ℝ := if e=0 then p else 1
def delay (X : Ω → ℕ) (e : ℕ) (w : Ω) := if e=0 then X w else 1

lemma fixed : Geo μ (fun _ => 1) 1 := by
  refine ⟨by norm_num,le_rfl,measurable_const,fun _ => le_rfl,?_⟩
  intro t
  cases t <;> simp

lemma valid {X : Ω → ℕ} {p : ℝ} (h : Geo μ X p) (e : ℕ) :
    Geo μ (delay X e) (param p e) := by
  by_cases q : e=0
  · subst e; exact h
  · simpa [show delay X e = (fun w => if e=0 then X w else 1) from rfl,param,q] using (fixed (μ:=μ))

lemma cert (t : ℕ) : tolls (routes t) {0} {0} (fun _ => t) := by
  intro Q hq
  simp only [routes,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl
  · simp
  · have a : ({0} : Finset ℕ) \ Icc 1 t = {0} := by ext i;simp;omega
    have b : Icc 1 t \ ({0} : Finset ℕ) = Icc 1 t := by ext i;simp;omega
    rw [a,b];simp

lemma bill (p : ℝ) (t : ℕ) (h : 1/p ≤ t) : d2 (connected t) (param p) = 1/p := by
  have a : price (param p) {0} = 1/p := by simp [price,param]
  have b : price (param p) (Icc 1 t) = t := by
    have e (i : ℕ) (hi : i ∈ Icc 1 t) : 1 / param p i = 1 := by
      have := (mem_Icc.mp hi).1
      simp [param,show i ≠ 0 by omega]
    unfold price
    rw [sum_congr rfl e];simp
  unfold d2
  simp only [routes,inf'_insert (singleton_nonempty _),inf'_singleton]
  rw [a,b];exact min_eq_left h

lemma fastest (X : Ω → ℕ) (t : ℕ) (w : Ω) :
    best (connected t) (delay X) w = min (X w:ℝ) t := by
  have a : time (delay X) {0} w = X w := by simp [time,delay]
  have b : time (delay X) (Icc 1 t) w = t := by
    have e (i : ℕ) (hi : i ∈ Icc 1 t) : (delay X i w:ℝ) = 1 := by
      have := (mem_Icc.mp hi).1
      simp [delay,show i ≠ 0 by omega]
    unfold time
    rw [sum_congr rfl e];simp
  unfold best
  simp only [routes,inf'_insert (singleton_nonempty _),inf'_singleton]
  simp [a,b]
end
end Routes
