import Pairs
namespace Pack
open Finset
variable {n : ℕ}

lemma number (n : ℕ) : (tests n).card = n.choose 2 * 4 := by
  rw [card_eq_sum_card_fiberwise (s := tests n) (t := univ) (f := fun e => e.2.1)
    (fun _ _ => mem_univ _)]
  have ht : n.choose 2 = ∑ i : Fin n, i.val := by
    rw [Nat.choose_two_right, Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
  rw [ht,sum_mul]
  apply sum_congr rfl
  intro i _
  have e : ((Iio i) ×ˢ (univ : Finset (Bool × Bool))).card = i.val * 4 := by
    simp [Fin.card_Iio]
  rw [← e]
  refine card_bij' (fun p _ => (p.1.1,p.1.2,p.2.2)) (fun q _ => ((q.1,q.2.1),(i,q.2.2)))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨j,a⟩,⟨k,b⟩⟩ h
    simp [tests] at h
    simp [show j < i by rw [← h.2];exact h.1]
  · rintro ⟨j,a,b⟩ h
    simp [tests] at *
    exact h
  · rintro ⟨⟨j,a⟩,⟨k,b⟩⟩ h
    simp [tests] at h
    simp [h.2]
  · intros; rfl

lemma leftover {a b : EndPt n} (h : a.1 < b.1) (r : EndPt n) :
    (joinSite (site a) (site b) (site r)).1 ∈ univ.erase b.1 := by
  simp only [joinSite,site,mem_erase,mem_univ,and_true]
  by_cases u : r.1 = b.1
  · simp [u,h.ne',h.ne]
  by_cases v : r.1 = a.1 <;> simp [v,u,h.ne]

lemma unique {a b c d : EndPt n} (h : a.1 < b.1) (g : c.1 < d.1)
    (e : joinSite (site a) (site b) (site c) = joinSite (site a) (site b) (site d)) :
    (a,b) = (c,d) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  obtain ⟨k,s⟩ := c
  obtain ⟨l,t⟩ := d
  simp only at h g
  have eq : k = i ∧ l = j := by
    have E := congrArg Prod.fst e
    simp only [joinSite,site] at E
    split_ifs at E <;> simp only at E <;> omega
  obtain ⟨rfl,rfl⟩ := eq
  cases u <;> cases v <;> cases s <;> cases t <;>
    simp [joinSite,site,h.ne'] at e ⊢ <;> omega

end Pack
