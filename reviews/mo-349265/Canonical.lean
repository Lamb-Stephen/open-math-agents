import Square
namespace CoreTriples

def y (x : ℕ) := if x%2=0 then (x/2)^2 - 1 else 2*(x/2)*(x/2+1)
def canon (x : ℕ) : T := ⟨x,y x,if x%2=0 then y x + 2 else y x + 1⟩

lemma evenEq {x : ℕ} (hx : 5 ≤ x) (e : x%2=0) : 4*y x+4=x^2 := by
  have a : 2*(x/2)=x := by omega
  have b : 1 ≤ (x/2)^2 := by nlinarith [show 2 ≤ x/2 by omega]
  rw [y,if_pos e, Nat.mul_sub]
  have z := congrArg (fun u : ℕ => u^2) a
  rw [mul_pow] at z
  omega

lemma oddEq {x : ℕ} (e : x%2≠0) : 2*y x+1=x^2 := by
  have a : 2*(x/2)+1=x := by omega
  rw [y,if_neg e]
  have z := congrArg (fun u : ℕ => u^2) a
  nlinarith

lemma valid {x : ℕ} (hx : 5 ≤ x) : Valid (canon x) := by
  simp only [Valid,canon]
  split
  · next e =>
    have a := evenEq hx e
    have b : 6 ≤ x := by omega
    exact ⟨by omega,by nlinarith,by omega,by nlinarith⟩
  · next e =>
    have a := oddEq e
    exact ⟨by omega,by nlinarith,by omega,by nlinarith⟩

lemma same {f g : ℕ} (hf : 5 ≤ f) (h : f < g) (a : f%2=g%2) :
    Different (canon f) (canon g) := by
  change y f * g ≠ y g * f
  have v := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by omega : 0<f) (by omega : 0<g))
  by_cases z : f%2=0
  · have l := congrArg (fun x => x*g) (evenEq hf z)
    have r := congrArg (fun x => x*f) (evenEq (by omega : 5 ≤ g) (by omega))
    linarith
  · have l := congrArg (fun x => x*g) (oddEq z)
    have r := congrArg (fun x => x*f) (oddEq (by omega : g%2≠0))
    linarith

lemma far {f g : ℕ} (hf : 5 ≤ f) (h : 2*f < g) :
    Different (canon f) (canon g) := by
  have a : 2*y f+1 ≤ f^2 := by
    by_cases e : f%2=0
    · have := evenEq hf e;omega
    · exact (oddEq e).le
  have b : g^2 ≤ 4*y g+4 := by
    by_cases e : g%2=0
    · exact (evenEq (by omega) e).ge
    · have := oddEq e;omega
  change y f * g ≠ y g * f
  have v := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by omega : 0<f) (by omega : 0<g))
  linarith [Nat.mul_le_mul_right g a,Nat.mul_le_mul_right f b]
end CoreTriples
