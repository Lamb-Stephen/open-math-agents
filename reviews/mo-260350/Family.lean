import Avoid
namespace Ratios
open Finset

theorem large (b t N : ℕ) (hb : 2 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ S : Finset (ZMod p), 0 ∉ S ∧ S.card = t ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ m : ℕ, b*m ≤ (b-1)*p → y ≠ (m:ZMod p)*x := by
  let s := Ico (t+1) (2*t+1)
  have mem {i} (h : i ∈ s) : t+1 ≤ i ∧ i ≤ 2*t := by
    simpa [s,Nat.lt_succ_iff] using h
  have u (i) (h : i ∈ s) : 0 < term b i := by
    have a := grow hb (show 0 < i by have := mem h;omega)
    simpa [term] using a
  have z : (∏ i ∈ s, term b i) ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => (u i hi).ne')
  obtain ⟨p,hp,l,h⟩ := Nat.exists_prime_gt_modEq_one (N + term b (2*t)) z
  have v (i) (e : i ∈ s) : term b i < p :=
    ((grow hb).monotone (mem e).2).trans_lt (by omega)
  let f := fun i => (term b i : ZMod p)
  have inj : Set.InjOn f s := by
    intro i hi j hj he
    exact (grow hb).injective (((ZMod.natCast_eq_natCast_iff _ _ p).mp he).eq_of_lt_of_lt
      (v i hi) (v j hj))
  refine ⟨p,hp,by omega,s.image f,?_,?_,?_⟩
  · intro e
    obtain ⟨i,hi,he⟩ := mem_image.mp e
    have c : (term b i:ZMod p) = ((0:ℕ):ZMod p) := by simpa using he
    exact (u i hi).ne' (((ZMod.natCast_eq_natCast_iff _ _ p).mp c).eq_of_lt_of_lt
      (v i hi) hp.pos)
  · rw [card_image_of_injOn inj]
    unfold s;rw [Nat.card_Ico];omega
  · intro x hx y hy ne m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have a := mem hi
    have c := mem hj
    obtain ⟨r,hr,hs,hz⟩ := remainder (i:=i) (j:=j) hb (by omega) (by omega)
      (fun e => ne (congrArg f e)) (by omega)
    exact impossible hb hp.pos (v j hj) (h.of_dvd (dvd_prod_of_mem _ hi)) hr hs hz hm

theorem halfExamples (t N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ S : Finset (ZMod p), 0 ∉ S ∧ S.card = t ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ m : ℕ, m ≤ p/2 → y ≠ (m:ZMod p)*x := by
  obtain ⟨p,hp,l,S,h,g,f⟩ := large 2 t N le_rfl
  exact ⟨p,hp,l,S,h,g,fun x hx y hy ne m hm => f x hx y hy ne m (by omega)⟩
end Ratios
