import DataCube
namespace Cube
def plus (x y : I) : I := ⟨(x.val ^^^ y.val)%8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000
lemma chars : (∀ a b i, H (plus a b) i = H a i * H b i) ∧
    (∀ a i, H a i = 1 ∨ H a i = -1) ∧
    (∀ i j, add8 (fun a => H a i * H a j) = if i=j then 8 else 0) ∧
    (∀ a b, add8 (fun i => H a i * H b i) = if a=b then 8 else 0) := by
  decide +kernel

theorem normalized (i j : I) :
    (∑ a, (H a i : ℝ)*H a j)/8 = if i=j then 1 else 0 := by
  have a := chars.2.2.1 i j
  rw [← eight] at a
  have b := congrArg (fun z : ℤ => (z : ℝ)) a
  by_cases h : i=j <;> simp only [h, if_true, if_false] at b ⊢ <;>
    push_cast at b <;> rw [b] <;> norm_num
end Cube
