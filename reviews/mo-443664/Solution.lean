import Chars
import BlockExtreme
import Binary
import ProductFormula
namespace Cube
open Finset
lemma binary_char {d : ℕ} (a b p : Bits d) :
    Wb (fun i => xor (a i) (b i)) p = Wb a p * Wb b p := by
  unfold Wb
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  dsimp only
  cases a i <;> cases b i <;> cases p i <;> norm_num [sign]

theorem main :
    (Extreme (scaled M) ∧ scaled M 2 1 = 1/3) ∧
    ∀ d : ℕ, BE (Wb (d:=d)) (block (scaled M)) ∧
      ∀ a : Bits d, block (scaled M) (2,a) (1,a) = 1/3 := by
  have h : M 2 1 = 1 := by decide
  have u : scaled M 2 1 = 1/3 := by simp [scaled,h]
  exact ⟨⟨vertex,u⟩,fun d => ⟨product (binary d),fun a => by simp [block,u]⟩⟩
#print axioms main
#print axioms formula
#print axioms normalized
#print axioms binary_char
#print axioms vertex
end Cube
