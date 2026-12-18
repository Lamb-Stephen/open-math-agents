import Classification
namespace Tri

lemma small (m k : ℕ) (hm : 2 ≤ m) (h : m ≤ 100) (hk : 1 ≤ k) :
    (∃ j, m^2*T k = T j) ↔
      m = 4*k+2 ∨ (m=35 ∧ k=1) ∨ (m=99 ∧ k=2) := by
  rw [square m k hm hk]
  let s : ℤ := 2*k+1
  have hs : 3 ≤ s := by unfold s;omega
  have b : 35 ≤ U s 3 := by
    have e : U s 3 = 4*s^2-1 := by norm_num [U];ring
    nlinarith
  constructor
  · rintro ⟨r,t⟩
    change (m:ℤ) = U s (r+2) at t
    cases r with
    | zero =>
      left
      norm_num [U,s] at t
      omega
    | succ r =>
      cases r with
      | zero =>
        have e : U s 3 = 4*s^2-1 := by norm_num [U];ring
        rw [e] at t
        have sl : s < 7 := by nlinarith [show (m:ℤ) ≤ 100 by omega]
        unfold s at *
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl <;> norm_num at t <;> omega
      | succ r =>
        have grow (i : ℕ) : U s 4 ≤ U s (i+4) := by
          induction i with
          | zero => exact le_rfl
          | succ i ih => exact ih.trans (orbit s hs (i+4)).2.1.le
        have c := (orbit s hs 2).2.1
        have z : U s 4 = 2*s*U s 3-U s 2 := by rw [U]
        have d : 100 < U s 4 := by
          change U s 2 < U s 3 at c
          nlinarith
        have := grow r
        change (m:ℤ) = U s (r+4) at t
        omega
  · rintro (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨0,?_⟩
      norm_num [U]
      omega
    · exact ⟨1,by decide⟩
    · exact ⟨1,by decide⟩

theorem table (m : ℕ) (hm : 2 ≤ m) (u : m ≤ 100) :
    a (m^2) = if m=35 then 1 else if m=99 then 3 else
      if m%4=2 ∧ 6 ≤ m then T (m/4) else 0 := by
  split
  · subst m
    exact eval _ 1 ⟨by decide, (small _ _ hm u (by decide)).mpr (by decide)⟩
      (fun _ h => h.1)
  split
  · subst m
    apply eval _ 2 ⟨by decide,(small _ _ hm u (by decide)).mpr (by decide)⟩
    intro k hk
    have := (small _ _ hm u hk.1).mp hk.2
    omega
  split
  · apply eval _ (m/4) ⟨by omega,(small _ _ hm u (by omega)).mpr (by omega)⟩
    intro k hk
    have := (small _ _ hm u hk.1).mp hk.2
    omega
  · rw [zero]
    rintro ⟨k,j,hk,e⟩
    have := (small _ _ hm u hk).mp ⟨j,e⟩
    omega

#print axioms Tri.main
#print axioms Tri.square
#print axioms Tri.table
end Tri
