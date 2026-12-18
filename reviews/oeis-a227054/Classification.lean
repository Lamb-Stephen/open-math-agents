import Square
namespace Tri
open Classical
noncomputable section

def good (n k : ℕ) := 1 ≤ k ∧ ∃ j, n*T k = T j

def a (n : ℕ) : ℕ :=
  if h : ∃ k, good n k then T (Nat.find h) else 0

lemma positive (k : ℕ) (h : 1 ≤ k) : 0 < T k := by
  have e := two_T k
  nlinarith

lemma zero (n : ℕ) : a n = 0 ↔ IsZero n := by
  unfold a IsZero
  split
  · rename_i h
    have hp := positive _ (Nat.find_spec h).1
    obtain ⟨k,u,j,v⟩ := h
    simp only [hp.ne',false_iff,not_not]
    exact ⟨k,j,u,v⟩
  · rename_i h
    exact iff_of_true rfl (fun ⟨k,j,u,v⟩ => h ⟨k,u,j,v⟩)

lemma eval (n k : ℕ) (h : good n k) (least : ∀ l, good n l → k ≤ l) :
    a n = T k := by
  have e : ∃ l, good n l := ⟨k,h⟩
  rw [a,dif_pos e,le_antisymm (Nat.find_min' e h) (least _ (Nat.find_spec e))]

def missing (m : ℕ) := ∀ k r : ℕ, 1 ≤ k → k ≤ m → r ≤ m →
    (m:ℤ) ≠ U (2*k+1) (r+2)

lemma criterion (m : ℕ) (hm : 2 ≤ m) : IsZero (m^2) ↔ missing m := by
  constructor
  · intro h k r hk _ _ eq
    obtain ⟨j,e⟩ := (square m k hm hk).mpr ⟨r,eq⟩
    exact h ⟨k,j,hk,e⟩
  · rintro h ⟨k,j,hk,e⟩
    obtain ⟨r,eq⟩ := (square m k hm hk).mp ⟨j,e⟩
    have := bound (2*k+1) (by omega) r
    exact h k r hk (by omega) (by omega) eq

theorem main (n : ℕ) (hn : 1 ≤ n) :
    a n = 0 ↔ ∃ m : ℕ, 2 ≤ m ∧ n=m^2 ∧ missing m := by
  rw [zero]
  constructor
  · intro h
    have sq : IsSquare (n:ℤ) := by
      by_contra he
      exact notzero_nonsq n hn he h
    obtain ⟨z,hz⟩ := sq
    have e : n = z.natAbs^2 := by
      have h' := congrArg Int.natAbs hz
      simpa [Int.natAbs_mul,pow_two] using h'
    have hm : 2 ≤ z.natAbs := by
      by_contra! u
      have : z.natAbs = 0 ∨ z.natAbs = 1 := by omega
      rcases this with t|t <;> rw [t] at e <;> norm_num at e
      · omega
      · exact h ⟨1,1,by decide,by rw [e,one_mul]⟩
    exact ⟨_,hm,e,(criterion _ hm).mp (e ▸ h)⟩
  · rintro ⟨m,hm,rfl,h⟩
    exact (criterion _ hm).mpr h
end
end Tri
