import Machine
namespace Cycle
open Kind
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem check_plain : test (fun r s t => paths plain t 5 r s == paths plain t 4 r s + paths plain t 3 r s) := by decide +kernel

theorem start_plain : total plain 4 = 7 ∧ total plain 5 = 11 := by
  unfold total
  simp only [add_up]
  decide +kernel

theorem check_third : test (fun r s t => paths third t 8 r s == paths third t 6 r s + paths third t 3 r s) := by decide +kernel

theorem start_third : total third 4 = 2 ∧ total third 5 = 5 ∧ total third 6 = 2 ∧ total third 7 = 7 ∧ total third 8 = 2 := by
  unfold total
  simp only [add_up]
  decide +kernel

theorem check_tight : test (fun r s t => paths tight t 7 r s + paths tight t 3 r s == 2*paths tight t 5 r s) := by decide +kernel

theorem start_tight : total tight 4 = 2 ∧ total tight 5 = 5 ∧ total tight 6 = 2 ∧ total tight 7 = 7 := by
  unfold total
  simp only [add_up]
  decide +kernel

end Cycle
