import Peel
import Feed
namespace CoreTriples
open Finset

lemma necessary {K d : ℕ} {t : T} (h : Live d t) (a : t.a ≤ K) :
    t ∈ stage K d := by
  induction d generalizing t with
  | zero => exact pool_iff.mpr ⟨h,a⟩
  | succ d ih =>
    refine step_iff.mpr ⟨ih h.1 a,?_⟩
    intro x hx b
    obtain ⟨u,g,m,l⟩ := h.2 x hx
    exact ⟨u,ih l ((bounds (sound l) m).2.1.trans b),g,m⟩

lemma support {K x : ℕ} {t : T} (h : t ∈ core K) (a : Has t x) (b : x ≤ K) :
    ∃ u ∈ core K, u ≠ t ∧ Has u x := by
  have g : t ∈ step K (core K) := by rwa [fixed]
  exact (step_iff.mp g).2 x a b

lemma sufficient {K : ℕ} (hk : 12 ≤ K) {t : T} (h : t ∈ core K) : Stable t := by
  have a : t.a ≤ K := (pool_iff.mp (initial _ _ h)).2
  intro d
  induction d generalizing t with
  | zero => exact (pool_iff.mp (initial _ _ h)).1
  | succ d ih =>
    have prev := ih h a
    refine ⟨prev,?_⟩
    intro x hx
    by_cases b : x ≤ K
    · obtain ⟨u,g,q,r⟩ := support h hx b
      exact ⟨u,q,r,ih g (pool_iff.mp (initial _ _ g)).2⟩
    · have ne : t ≠ canon x := fun e => by
        have eq : t.a = x := congrArg T.a e
        omega
      exact ⟨canon x,Ne.symm ne,.inl rfl,feed d (by omega) hx ne prev⟩

theorem tripleTest {K : ℕ} (hk : 12 ≤ K) {t : T} (a : t.a ≤ K) :
    Stable t ↔ t ∈ core K := ⟨fun h => necessary (h _) a,sufficient hk⟩

theorem test {K : ℕ} (hk : 12 ≤ K) (x : ℕ) (hx : x ≤ K) :
    Survives x ↔ ∃ t ∈ core K, Has t x := by
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨t,(tripleTest hk ((bounds (h 0) g).2.1.trans hx)).mp h,g⟩
  · rintro ⟨t,h,g⟩
    exact ⟨t,sufficient hk h,g⟩

def check (x : ℕ) : Bool := decide (∃ t ∈ core (max 12 x), Has t x)

theorem algorithm (x : ℕ) : check x = true ↔ Survives x := by
  rw [check,decide_eq_true_eq]
  exact (test (le_max_left _ _) x (le_max_right _ _)).symm
end CoreTriples
