import Simple
import Top
namespace Pack
open Polynomial Finset
variable {n : ℕ}

lemma second (hn : 0 < n) (T : List (EndPt n × EndPt n)) (h : T.Nodup)
    (ht : ∀ e ∈ T, e.1.1 < e.2.1) :
    (formula univ site T).coeff (n-1) = -(T.length : ℤ) := by
  induction T with
  | nil =>
    have ne : n-1 ≠ n := by omega
    simp [formula,coeff_X_pow,ne]
  | cons p T ih =>
    obtain ⟨a,b⟩ := p
    have lt : a.1 < b.1 := ht (a,b) (by simp)
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    have ht' := fun e (he : e ∈ T) => ht e (List.mem_cons_of_mem _ he)
    have u := top T (univ.erase b.1) (joinSite (site a) (site b) ∘ site)
      (leftover lt) (fun e he eq => h1 (by rw [unique lt (ht' e he) eq];exact he))
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
    have neq : (site a).1 ≠ (site b).1 := lt.ne
    rw [formula,if_neg neq,coeff_sub,ih h2 ht',show (site b).1 = b.1 from rfl,u,List.length_cons]
    push_cast
    ring

theorem leading (n : ℕ) :
    (answer n).coeff n = 1 ∧ ∀ d > n, (answer n).coeff d = 0 := by
  unfold answer
  constructor
  · have h := top (tests n).toList univ site (fun _ => mem_univ _) (by
      intro e he eq
      have lt := (mem_filter.mp (mem_toList.mp he)).2
      exact lt.ne (congrArg (fun x : Site (Fin n) => x.1) eq))
    simpa using h
  · intro d hd
    exact above _ _ _ _ (by simpa)

theorem coefficient (hn : 0 < n) :
    (answer n).coeff (n-1) = -4 * (n.choose 2 : ℤ) := by
  unfold answer
  rw [second hn (tests n).toList (nodup_toList _) (fun e he => (mem_filter.mp (mem_toList.mp he)).2),
      length_toList,number]
  push_cast
  ring
end Pack

#print axioms Pack.main
#print axioms Pack.polynomial
#print axioms Pack.leading
#print axioms Pack.coefficient
