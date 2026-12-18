import Chain
namespace Bend
noncomputable section
variable {s : ℕ → Sphere}

theorem apart (h : Chain s) (i k : ℕ) :
    B (lift (s (i+k+1))) (lift (s i)) ≤ -2 ∧
    B (lift (s (i+k+1))) (lift (s i)) ≤ B (lift (s (i+k))) (lift (s i)) ∧
    B (lift (s (i+k+2))) (lift (s i)) ≤ B (lift (s (i+k+1))) (lift (s i)) ∧
    B (lift (s (i+k+3))) (lift (s i)) ≤ B (lift (s (i+k+2))) (lift (s i)) ∧
    B (lift (s (i+k+4))) (lift (s i)) ≤ B (lift (s (i+k+3))) (lift (s i)) := by
  induction k with
  | zero =>
    have f := (mutual_iff ..).mp (h.group i)
    simp only [Nat.add_zero, sym (lift (s (i+1))) (lift (s i)),
      sym (lift (s (i+2))) (lift (s i)),sym (lift (s (i+3))) (lift (s i)),
      sym (lift (s (i+4))) (lift (s i)),f.ab,f.ac,f.ad,f.ae,f.aa]
    norm_num
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    refine ⟨c.trans a,c,d,e,?_⟩
    have w := other ((mutual_iff ..).mp (h.group (i+k))) ((mutual_iff ..).mp (h.group (i+k+1)))
      (fun E => h.advance _ (inject E))
    change B (lift (s (i+k+5))) _ ≤ B (lift (s (i+k+4))) _
    rw [w,nextV,sub,add,add,add]
    linarith

def distSq (p q : Sphere) := (p.x-q.x)^2+(p.y-q.y)^2+(p.z-q.z)^2

theorem identity (p q : Sphere) :
    distSq p q - (p.r+q.r)^2 = -(B (lift p) (lift q)+2)*p.r*q.r := by
  simp [distSq,lift,B]
  field_simp [p.nz,q.nz]
  ring

theorem radius (h : Chain s) (n : ℕ) : 0 < (s (n+1)).r ∧ (s (n+1)).r ≤ 1/2 := by
  have b : 2 ≤ bend s (n+1) := by
    induction n with
    | zero => exact h.initial.2.1.ge
    | succ n ih => exact ih.trans (positive h.initial (recurrence h) n).2.2.1
  unfold bend at b
  have p := one_div_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) b)
  exact ⟨p,by have := (le_div_iff₀ p).mp b; linarith⟩

def Packing (s : ℕ → Sphere) : Prop :=
  (s 0).r = -1 ∧
  (∀ n, 0 < (s (n+1)).r ∧ (s (n+1)).r ≤ 1/2 ∧
    distSq (s (n+1)) (s 0) ≤ (1-(s (n+1)).r)^2) ∧
  ∀ i j, 0 < i → i < j → ((s j).r+(s i).r)^2 ≤ distSq (s j) (s i)

theorem packing (h : Chain s) : Packing s := by
  have z := h.initial.1
  unfold bend at z
  have r : (s 0).r = -1 := by
    have := (div_eq_iff (s 0).nz).mp z
    linarith
  refine ⟨r,fun n => ⟨(radius h n).1,(radius h n).2,?_⟩,?_⟩
  · have a := (apart h 0 n).1
    rw [Nat.zero_add] at a
    have u := identity (s (n+1)) (s 0)
    rw [r] at u
    nlinarith [(radius h n).1]
  · rintro (_|i) j hi hj
    · omega
    obtain ⟨k,rfl⟩ : ∃ k, j = i.succ+k+1 := ⟨j-i.succ-1,by omega⟩
    apply sub_nonneg.mp
    rw [identity]
    exact mul_nonneg (mul_nonneg (by linarith [(apart h i.succ k).1])
      (radius h _).1.le) (radius h i).1.le
end
end Bend
