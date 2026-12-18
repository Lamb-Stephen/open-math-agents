import Transfer
import Grid
namespace Lattice
open Finset
noncomputable section
variable {m n : ℕ}

lemma strip (q : Bool) (c : ℤ) (S : Finset (Grid m (n+1))) (h : ∀ X ∈ S, Good q c X)
    (Y : Grid m n) (hy : Good q c Y) :
    (∑ X ∈ S.filter (fun Z => prev Z=Y), cost q X) ≤ 3*base q^m * cost q Y := by
  let T := S.filter (fun Z => prev Z=Y)
  have j : Set.InjOn offsets (↑T : Set (Grid m (n+1))) := by
    intro X hx Z hz
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨d,e⟩ := mem_filter.mp hz
    exact identical (h X a) (h Z d) (b.trans e.symm)
  let a := diff (last Y)
  have p : ∀ i, |a i| ≤ 1 := hy.2.1 (Fin.last n)
  have e : (∑ X ∈ T, cost q X) = ∑ s ∈ T.image offsets, path q a s := by
    rw [sum_image j]
    apply sum_congr rfl
    intro X hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rw [cost_path (h X u),v]
  rw [e]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ =>
    prod_nonneg (fun i _ => cell0 _ _ _ _))).trans (extension q a p)

lemma strip_bound (q : Bool) (c : ℤ) (S : Finset (Grid m (n+1)))
    (h : ∀ X ∈ S, Good q c X) :
    (∑ X ∈ S, cost q X) ≤ 3*base q^m * ∑ Y ∈ S.image prev, cost q Y := by
  rw [← sum_fiberwise_of_maps_to (fun X hx => mem_image_of_mem prev (show X ∈ S from hx))
    (cost q),mul_sum]
  apply sum_le_sum
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  exact strip q c S h _ (goodPrev (h _ hx))
end
end Lattice
