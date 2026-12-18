import Triples
namespace CoreTriples
open Finset

def decode (a u : ℕ) : T :=
  let v := a^2/u
  ⟨a,(v-u)/2,(v+u)/2⟩

lemma recover {t : T} (h : Valid t) :
    t.c-t.b ≤ t.a ∧ decode t.a (t.c-t.b) = t := by
  rcases t with ⟨a,b,c⟩
  change c-b ≤ a ∧ decode a (c-b) = ⟨a,b,c⟩
  simp only [Valid] at h
  let u := c-b
  have v : c=u+b := by unfold u;omega
  have e : a^2 = u*(c+b) := by
    have w := h.2.2.2
    rw [v] at w ⊢
    nlinarith
  have g : 0<u := by omega
  constructor
  · change u ≤ a
    nlinarith
  · change decode a u = _
    have z : a^2/u = c+b := by rw [e,Nat.mul_div_cancel_left _ g]
    change T.mk a ((a^2/u-u)/2) ((a^2/u+u)/2) = _
    rw [z,T.mk.injEq]
    exact ⟨rfl,by omega,by omega⟩

def pool (K : ℕ) : Finset T :=
  (((range (K+1)) ×ˢ (range (K+1))).image (fun p => decode p.1 p.2)).filter Valid

lemma pool_iff {K t} : t ∈ pool K ↔ Valid t ∧ t.a ≤ K := by
  constructor
  · intro h
    obtain ⟨h,g⟩ := mem_filter.mp h
    obtain ⟨⟨a,u⟩,e,rfl⟩ := mem_image.mp h
    exact ⟨g,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp e).1)⟩
  · rintro ⟨h,g⟩
    obtain ⟨u,v⟩ := recover h
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(t.a,t.c-t.b),?_,v⟩,h⟩
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩
end CoreTriples
