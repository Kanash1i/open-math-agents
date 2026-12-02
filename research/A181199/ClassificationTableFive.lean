import ClassificationTableDataFive
import WidthNormalization

/-! Generated kernel checks for the individual reduced graphs and all signed coefficient totals. -/

namespace A181199.ClassTable.Five

open A181199.Networks Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem valid0 : ∀ s : Fin 26, Valid shapes (terms s) (terms 0) (row0 s) := by decide +kernel

private theorem valid1 : ∀ s : Fin 26, Valid shapes (terms s) (terms 1) (row1 s) := by decide +kernel

private theorem valid2 : ∀ s : Fin 26, Valid shapes (terms s) (terms 2) (row2 s) := by decide +kernel

private theorem valid3 : ∀ s : Fin 26, Valid shapes (terms s) (terms 3) (row3 s) := by decide +kernel

private theorem valid4 : ∀ s : Fin 26, Valid shapes (terms s) (terms 4) (row4 s) := by decide +kernel

private theorem valid5 : ∀ s : Fin 26, Valid shapes (terms s) (terms 5) (row5 s) := by decide +kernel

private theorem valid6 : ∀ s : Fin 26, Valid shapes (terms s) (terms 6) (row6 s) := by decide +kernel

private theorem valid7 : ∀ s : Fin 26, Valid shapes (terms s) (terms 7) (row7 s) := by decide +kernel

private theorem valid8 : ∀ s : Fin 26, Valid shapes (terms s) (terms 8) (row8 s) := by decide +kernel

private theorem valid9 : ∀ s : Fin 26, Valid shapes (terms s) (terms 9) (row9 s) := by decide +kernel

private theorem valid10 : ∀ s : Fin 26, Valid shapes (terms s) (terms 10) (row10 s) := by decide +kernel

private theorem valid11 : ∀ s : Fin 26, Valid shapes (terms s) (terms 11) (row11 s) := by decide +kernel

private theorem valid12 : ∀ s : Fin 26, Valid shapes (terms s) (terms 12) (row12 s) := by decide +kernel

private theorem valid13 : ∀ s : Fin 26, Valid shapes (terms s) (terms 13) (row13 s) := by decide +kernel

private theorem valid14 : ∀ s : Fin 26, Valid shapes (terms s) (terms 14) (row14 s) := by decide +kernel

private theorem valid15 : ∀ s : Fin 26, Valid shapes (terms s) (terms 15) (row15 s) := by decide +kernel

private theorem valid16 : ∀ s : Fin 26, Valid shapes (terms s) (terms 16) (row16 s) := by decide +kernel

private theorem valid17 : ∀ s : Fin 26, Valid shapes (terms s) (terms 17) (row17 s) := by decide +kernel

private theorem valid18 : ∀ s : Fin 26, Valid shapes (terms s) (terms 18) (row18 s) := by decide +kernel

private theorem valid19 : ∀ s : Fin 26, Valid shapes (terms s) (terms 19) (row19 s) := by decide +kernel

private theorem valid20 : ∀ s : Fin 26, Valid shapes (terms s) (terms 20) (row20 s) := by decide +kernel

private theorem valid21 : ∀ s : Fin 26, Valid shapes (terms s) (terms 21) (row21 s) := by decide +kernel

private theorem valid22 : ∀ s : Fin 26, Valid shapes (terms s) (terms 22) (row22 s) := by decide +kernel

private theorem valid23 : ∀ s : Fin 26, Valid shapes (terms s) (terms 23) (row23 s) := by decide +kernel

private theorem valid24 : ∀ s : Fin 26, Valid shapes (terms s) (terms 24) (row24 s) := by decide +kernel

private theorem valid25 : ∀ s : Fin 26, Valid shapes (terms s) (terms 25) (row25 s) := by decide +kernel

theorem all_valid (t s : Fin 26) : Valid shapes (terms s) (terms t) (rows t s) := by
  fin_cases t
  · exact valid0 s
  · exact valid1 s
  · exact valid2 s
  · exact valid3 s
  · exact valid4 s
  · exact valid5 s
  · exact valid6 s
  · exact valid7 s
  · exact valid8 s
  · exact valid9 s
  · exact valid10 s
  · exact valid11 s
  · exact valid12 s
  · exact valid13 s
  · exact valid14 s
  · exact valid15 s
  · exact valid16 s
  · exact valid17 s
  · exact valid18 s
  · exact valid19 s
  · exact valid20 s
  · exact valid21 s
  · exact valid22 s
  · exact valid23 s
  · exact valid24 s
  · exact valid25 s

theorem weights_correct (i : Fin 33) : coefficient (fun j => (terms j).coeff) idx i = weights i := by
  fin_cases i <;> decide +kernel

theorem sum_classes (n : ℕ) :
    A181199.Coefficients.matchingSum n = (coeffTable.map (fun row => (row.1 : ℝ) * classValue n row.2)).sum := by
  let c (j : Fin 26) := (terms j).coeff
  let F (i : Fin 33) := classValue n (shapes i)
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
      exact table_sum coeffTable n

end A181199.ClassTable.Five
