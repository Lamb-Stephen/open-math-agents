import Triples
namespace CoreTriples

def Different (s t : T) := s.b * t.a ≠ t.b * s.a

lemma distinct {s t : T} (h : Different s t) {u v : ℕ} (hu : 0<u) :
    scale u s ≠ scale v t := by
  intro g
  have a : u*s.a = v*t.a := congrArg T.a g
  have b : u*s.b = v*t.b := congrArg T.b g
  apply h
  apply Nat.eq_of_mul_eq_mul_left hu
  calc
    _ = u*s.b*t.a := by ring
    _ = v*t.b*t.a := by rw [b]
    _ = t.b*(v*t.a) := by ring
    _ = _ := by rw [← a];ring

theorem productLive (d : ℕ) {s t : T} (hs : Valid s) (ht : Valid t)
    (h : Different s t) {u} (a : Has t u) : Live d (scale u s) := by
  induction d generalizing s t u with
  | zero => exact scaled (bounds ht a).1 hs
  | succ d ih =>
    refine ⟨ih hs ht h a,?_⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩ : ∃ v, Has s v ∧ z = u*v := by
      rcases hz with hz|hz|hz
      · exact ⟨_,.inl rfl,hz⟩
      · exact ⟨_,.inr (.inl rfl),hz⟩
      · exact ⟨_,.inr (.inr rfl),hz⟩
    exact ⟨scale v t,Ne.symm (distinct h (bounds ht a).1),flip a,ih ht hs (Ne.symm h) hv⟩

def Grid (x : ℕ) := ∃ s t : T, Valid s ∧ Valid t ∧ Different s t ∧ x = s.a*t.a

lemma grid_support {x} (g : Grid x) (r : T) : ∃ u, u ≠ r ∧ Has u x ∧ Stable u := by
  obtain ⟨s,t,hs,ht,h,rfl⟩ := g
  by_cases a : scale t.a s = r
  · subst r
    exact ⟨scale s.a t,Ne.symm (distinct h ht.1),member (.inl rfl),
      fun d => productLive d ht hs (Ne.symm h) (.inl rfl)⟩
  · exact ⟨scale t.a s,a,flip (.inl rfl),fun d => productLive d hs ht h (.inl rfl)⟩

def Cycle (x : ℕ) := ∃ (y z w : ℕ) (a b c d : T),
  [x,y,z,w].Nodup ∧ [a,b,c,d].Nodup ∧ Stable a ∧ Stable b ∧ Stable c ∧ Stable d ∧
  Has a x ∧ Has a y ∧ Has b y ∧ Has b z ∧ Has c z ∧ Has c w ∧ Has d w ∧ Has d x

lemma gridCycle {x} (g : Grid x) : Cycle x := by
  obtain ⟨s,t,hs,ht,h,rfl⟩ := g
  have v : Different t s := Ne.symm h
  refine ⟨s.b*t.a,s.b*t.b,s.a*t.b,scale t.a s,scale s.b t,scale t.b s,scale s.a t,
    ?_,?_,fun d => productLive d hs ht h (.inl rfl),
    fun d => productLive d ht hs v (.inr (.inl rfl)),
    fun d => productLive d hs ht h (.inr (.inl rfl)),
    fun d => productLive d ht hs v (.inl rfl),flip (.inl rfl),flip (.inr (.inl rfl)),
    member (.inl rfl),member (.inr (.inl rfl)),flip (.inr (.inl rfl)),flip (.inl rfl),
    member (.inr (.inl rfl)),member (.inl rfl)⟩
  · have a := Nat.mul_lt_mul_of_pos_right hs.2.1 ht.1
    have b := Nat.mul_lt_mul_of_pos_left ht.2.1 (hs.1.trans hs.2.1)
    have c := Nat.mul_lt_mul_of_pos_left ht.2.1 hs.1
    have d := Nat.mul_lt_mul_of_pos_right hs.2.1 (ht.1.trans ht.2.1)
    unfold Different at h
    rw [mul_comm t.b s.a] at h
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_true,not_or]
    exact ⟨⟨a.ne,(a.trans b).ne,c.ne⟩,⟨b.ne,h⟩,d.ne'⟩
  · have e {p q : ℕ} {u : T} (a : p<q) (b : Valid u) : scale p u ≠ scale q u := by
      intro eq
      exact (Nat.mul_lt_mul_of_pos_right a b.1).ne (congrArg T.a eq)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_true,not_or]
    exact ⟨⟨distinct h ht.1,e ht.2.1 hs,distinct h ht.1⟩,
      ⟨distinct v (hs.1.trans hs.2.1), Ne.symm (e hs.2.1 ht)⟩,distinct h (ht.1.trans ht.2.1)⟩
end CoreTriples
