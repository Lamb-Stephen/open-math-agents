import Algorithm
namespace CoreTriples

set_option maxRecDepth 4000 in
lemma small {t} (h : Valid t) (a : t.c < 12) :
    t = ⟨3,4,5⟩ ∨ t = ⟨6,8,10⟩ := by
  have k : ∀ i j l : Fin 12, Valid ⟨i,j,l⟩ →
      (T.mk i j l = ⟨3,4,5⟩ ∨ T.mk i j l = ⟨6,8,10⟩) := by decide
  exact k ⟨t.a,h.2.1.trans (h.2.2.1.trans a)⟩ ⟨t.b,h.2.2.1.trans a⟩ ⟨t.c,a⟩ h

lemma twice {x} (s : Survives x) : ∃ t u, Stable t ∧ Stable u ∧ Has t x ∧ Has u x ∧ t ≠ u := by
  let K := max 12 x
  have l : x ≤ K := le_max_right _ _
  have r : 12 ≤ K := le_max_left _ _
  obtain ⟨t,g,h⟩ := (test r x l).mp s
  obtain ⟨u,p,q,v⟩ := support g h l
  exact ⟨t,u,sufficient r g,sufficient r p,h,v,Ne.symm q⟩

lemma reach {x} (s : Survives x) : ∃ y, 12 ≤ y ∧ Link x y := by
  obtain ⟨t,u,a,b,v,w,g⟩ := twice s
  by_cases h : 12 ≤ t.c
  · exact ⟨t.c,h,t,a,v,.inr (.inr rfl)⟩
  by_cases k : 12 ≤ u.c
  · exact ⟨u.c,k,u,b,w,.inr (.inr rfl)⟩
  rcases small (a 0) (lt_of_not_ge h) with rfl|rfl <;>
    rcases small (b 0) (lt_of_not_ge k) with rfl|rfl <;> simp [Has] at v w g <;> omega

theorem cycles (x : ℕ) (h : Survives x) :
    ∃ y z, Link x y ∧ Link y z ∧ Grid z ∧ Cycle z := by
  obtain ⟨u,r,t,g,a,b⟩ := reach h
  have c := regular (show Survives u from ⟨t,g,b⟩) r
  exact ⟨u,(canon u).b,⟨t,g,a,b⟩,⟨canon u,c,.inl rfl,.inr (.inl rfl)⟩,
    bridge r,gridCycle (bridge r)⟩

theorem oneStep (x : ℕ) (hx : 12 ≤ x) (h : Survives x) :
    ∃ z, x ≠ z ∧ Link x z ∧ Grid z ∧ Cycle z := by
  have c := regular h hx
  exact ⟨(canon x).b,(sound (c 0)).2.1.ne,⟨canon x,c,.inl rfl,.inr (.inl rfl)⟩,
    bridge hx,gridCycle (bridge hx)⟩
end CoreTriples
