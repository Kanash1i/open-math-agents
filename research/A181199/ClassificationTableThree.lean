import ClassificationTableDataThree

/-! Generated kernel checks for the individual reduced graphs and all signed coefficient totals. -/

namespace A181199.ClassTable.Three

open A181199.Networks Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem valid0 : ∀ s : Fin 4, Valid shapes (terms s) (terms 0) (row0 s) := by decide +kernel

private theorem valid1 : ∀ s : Fin 4, Valid shapes (terms s) (terms 1) (row1 s) := by decide +kernel

private theorem valid2 : ∀ s : Fin 4, Valid shapes (terms s) (terms 2) (row2 s) := by decide +kernel

private theorem valid3 : ∀ s : Fin 4, Valid shapes (terms s) (terms 3) (row3 s) := by decide +kernel

theorem all_valid (t s : Fin 4) : Valid shapes (terms s) (terms t) (rows t s) := by
  fin_cases t
  · exact valid0 s
  · exact valid1 s
  · exact valid2 s
  · exact valid3 s

theorem weights_correct (i : Fin 6) : coefficient (fun j => (terms j).coeff) idx i = weights i := by
  fin_cases i <;> decide +kernel

theorem sum_classes (n : ℕ) :
    A181199.ThreeRows.matchingSum n = (threeCoeffTable.map (fun row => (row.1 : ℝ) * classValue n row.2)).sum := by
  let c (j : Fin 4) := (terms j).coeff
  let F (i : Fin 6) := classValue n (shapes i)
  calc
    _ = ∑ t, ∑ s, (c t : ℝ) * c s * F (idx t s) := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      have hit := valid_sound shapes (terms s) (terms t) (rows t s) (all_valid t s) n
      rw [value_raw] at hit
      exact congrArg (fun z => (c t : ℝ) * c s * z) hit
    _ = ∑ i, (coefficient c idx i : ℝ) * F i := aggregate c idx F
    _ = _ := by
      simp only [c,weights_correct,F]
      exact table_sum threeCoeffTable n

end A181199.ClassTable.Three
