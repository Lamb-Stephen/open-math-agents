import Sites
namespace Pack
open Finset
variable {ι E : Type} [DecidableEq ι] [Fintype ι] {N : ℕ} [NeZero N]
open Classical in
noncomputable def good (S : Finset ι) (f : E → Site ι) (T : List (E × E)) (N : ℕ)
    [NeZero N] : Finset (ι → ZMod N) :=
  univ.filter fun x => inside S x ∧ clean f T x

variable {S : Finset ι} {f : E → Site ι} {T : List (E × E)}

lemma mem_good (x : ι → ZMod N) : x ∈ good S f T N ↔ inside S x ∧ clean f T x := by
  simp [good]

lemma base (S : Finset ι) (f : E → Site ι) (N : ℕ) [NeZero N] :
    (good S f [] N).card = N^S.card := by
  classical
  have e : (univ : Finset (S → ZMod N)).card = N^S.card := by
    rw [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_coe]
  rw [← e]
  refine card_bij' (fun x _ => fun i => x i.val)
    (fun y _ => fun i => if hi : i ∈ S then y ⟨i,hi⟩ else 0) ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro y _
    rw [mem_good]
    exact ⟨fun i hi => by simp [hi], by simp [clean]⟩
  · intro x hx
    funext i
    by_cases h : i ∈ S
    · simp [h]
    simp [h,(mem_good x |>.mp hx).1 i h]
  · intro y _
    funext i
    simp

lemma contract (p q : Site ι) (hp : p.1 ∈ S) (hq : q.1 ∈ S) (ne : p.1 ≠ q.1)
    (T : List (E × E)) (f : E → Site ι) (N : ℕ) [NeZero N] :
    ((good S f T N).filter fun x => value x p = value x q).card =
      (good (S.erase q.1) (joinSite p q ∘ f) T N).card := by
  classical
  apply card_bij' (fun x _ => merge p q x) (fun y _ => expand p q y)
  · intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := (mem_good x).mp h
    rw [mem_good,translate,recover x hx]
    refine ⟨?_,h2⟩
    intro i hi
    by_cases e : i = q.1
    · simp [merge,e,ne.symm]
    have u : i ∉ S := fun m => hi (mem_erase.mpr ⟨e,m⟩)
    have v : i ≠ p.1 := by grind
    simp [merge,e,v,h1 i u]
  · intro y hy
    rw [mem_good,translate] at hy
    rw [mem_filter,mem_good]
    refine ⟨⟨?_,hy.2⟩,tied ne y⟩
    intro i hi
    have u : i ≠ p.1 := by grind
    have v : i ≠ q.1 := by grind
    have e : i ∉ S.erase q.1 := fun m => hi (mem_erase.mp m).2
    simp [expand,u,v,hy.1 i e]
  · exact fun x hx => recover x (mem_filter.mp hx).2
  · exact fun y hy => restore p q y ((mem_good y |>.mp hy).1 _ (notMem_erase _ _))

end Pack
