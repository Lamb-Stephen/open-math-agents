import Cycles
import Fast
namespace CoreTriples

def survivors (N : ℕ) :=
  let s := sieve (max 12 N)
  (List.range (N+1)).filter (fun x => decide (∃ t ∈ s, Has t x))

theorem allCorrect (N x : ℕ) : x ∈ survivors N ↔ x ≤ N ∧ Survives x := by
  simp only [survivors,List.mem_filter,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq,sieve_eq]
  exact and_congr_right fun h => (test (le_max_left _ _) x (h.trans (le_max_right _ _))).symm

theorem main (x : ℕ) : (decideStable x = true ↔ Survives x) ∧
    (Survives x → ∃ y z, Link x y ∧ Link y z ∧ Grid z ∧ Cycle z) :=
  ⟨correct x,cycles x⟩

end CoreTriples
#print axioms CoreTriples.main
#print axioms CoreTriples.cycles
#print axioms CoreTriples.oneStep
#print axioms CoreTriples.allCorrect
#print axioms CoreTriples.correct
