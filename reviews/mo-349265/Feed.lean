import Canonical
namespace CoreTriples

theorem bridge {x : ℕ} (hx : 12 ≤ x) : Grid (canon x).b := by
  by_cases e : x%2=0
  · let f := x/2-1
    have a : 5 ≤ f := by unfold f;omega
    refine ⟨canon f,canon (f+2),valid a,valid (by omega),same a (by omega) (by omega),?_⟩
    change y x = f*(f+2)
    have v : x = 2*f+2 := by unfold f;omega
    have t := congrArg (fun u : ℕ => u^2) v
    nlinarith [evenEq (by omega) e]
  · let f := x/2
    have a : 5 ≤ f := by unfold f;omega
    refine ⟨canon f,canon (2*f+2),valid a,valid (by omega),far a (by omega),?_⟩
    change y x = f*(2*f+2)
    rw [y,if_neg e]
    unfold f
    ring

lemma feed (d : ℕ) {x : ℕ} (hx : 12 ≤ x) {t} (ha : Has t x) (ne : t ≠ canon x)
    (h : Live d t) : Live d (canon x) := by
  induction d generalizing x t with
  | zero => exact valid (by omega)
  | succ d ih =>
    have r := ih hx ha ne h.1
    refine ⟨r,?_⟩
    rintro z (rfl|rfl|rfl)
    · exact ⟨t,ne,ha,h.1⟩
    · obtain ⟨u,a,b,c⟩ := grid_support (bridge hx) (canon x)
      exact ⟨u,a,b,c d⟩
    · have b : x < (canon x).c := (sound r).2.1.trans (sound r).2.2.1
      have a : canon x ≠ canon (canon x).c := fun eq => b.ne (congrArg T.a eq)
      exact ⟨canon (canon x).c,Ne.symm a,.inl rfl,ih (by omega) (.inr (.inr rfl)) a r⟩

theorem regular {x : ℕ} (h : Survives x) (hx : 12 ≤ x) : Stable (canon x) := by
  obtain ⟨t,ht,ha⟩ := h
  by_cases ne : t = canon x
  · exact ne ▸ ht
  exact fun d => feed d hx ha ne (ht d)
end CoreTriples
