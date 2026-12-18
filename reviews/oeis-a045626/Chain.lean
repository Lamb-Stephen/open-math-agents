import Sphere
import Reflect
namespace Bend
noncomputable section
def Mutual (a b c d e : Sphere) : Prop :=
  Touch a b ∧ Touch a c ∧ Touch a d ∧ Touch a e ∧ Touch b c ∧ Touch b d ∧ Touch b e ∧ Touch c d ∧ Touch c e ∧ Touch d e

theorem mutual_iff (a b c d e : Sphere) :
    Mutual a b c d e ↔ Frame (lift a) (lift b) (lift c) (lift d) (lift e) := by
  unfold Mutual
  simp only [← contact]
  constructor
  · rintro ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
    exact ⟨unit _,unit _,unit _,unit _,unit _,ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  · intro h
    exact ⟨h.ab,h.ac,h.ad,h.ae,h.bc,h.bd,h.be,h.cd,h.ce,h.de⟩

def bend (s : ℕ → Sphere) (n : ℕ) := 1/(s n).r

def Initial (x : ℕ → ℝ) : Prop :=
  x 0 = -1 ∧ x 1 = 2 ∧ x 2 = 3 ∧ x 3 = 3 ∧ x 4 = 5

structure Chain (s : ℕ → Sphere) : Prop where
  initial : Initial (bend s)
  group : ∀ n, Mutual (s n) (s (n+1)) (s (n+2)) (s (n+3)) (s (n+4))
  advance : ∀ n, s (n+5) ≠ s n

def Law (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+5) = x (n+1)+x (n+2)+x (n+3)+x (n+4)-x n

theorem recurrence {s} (h : Chain s) : Law (bend s) := by
  intro n
  have k := other ((mutual_iff ..).mp (h.group n)) ((mutual_iff ..).mp (h.group (n+1)))
    (fun E => h.advance n (inject E))
  exact congrFun k 0

theorem positive {x : ℕ → ℝ} (i : Initial x) (h : Law x) (n : ℕ) :
    0 < x (n+1) ∧ x n ≤ x (n+1) ∧ x (n+1) ≤ x (n+2) ∧ x (n+2) ≤ x (n+3) ∧
    x (n+3) < x (n+4) := by
  induction n with
  | zero =>
    obtain ⟨a,b,c,d,e⟩ := i
    norm_num [a,b,c,d,e]
  | succ n ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    exact ⟨a.trans_le c,c,d,e.le,by rw [h n]; linarith⟩
end
end Bend
