import Assignment
import Graphs
namespace Molien

lemma even_degree {v k} {A : Graph v} (h : SRG A k) : k%2=0 := by
  have u := vertices h
  by_contra b
  have e : k=2*(k/2)+1 := by omega
  have g : k^2=4*((k/2)^2+(k/2))+1 := by
    have z := congrArg (fun t : ℕ => t^2) e
    linarith
  omega

theorem main {v k} {A : Graph v} (h : SRG A k) :
    (∀ f, Invariant (k-1) f ↔ f ∈ LinearMap.range (expand (k-1))) ∧
    Module.finrank ℂ (LinearMap.range (expand (k-1))) = triangles A ∧
    12*triangles A = k*(k^2+2) := by
  have a := even_degree h
  have b := h.large
  have n : (k-1)%2=1 := by omega
  have c := number n
  rw [Nat.sub_add_cancel (by omega)] at c
  have z := vertices h
  have e : v*k = 6*(reps (k-1)).card := by linarith [congrArg (fun x => x*k) z]
  have t : triangles A = (reps (k-1)).card := by
    rw [triangleFormula h,e,Nat.mul_div_cancel_left _ (by decide : 0<6)]
  exact ⟨basis n,(dimension n).trans t.symm,by rw [t,c]⟩
end Molien
#print axioms Molien.main
#print axioms Molien.association
#print axioms Molien.decomposition
#print axioms Molien.dimension
