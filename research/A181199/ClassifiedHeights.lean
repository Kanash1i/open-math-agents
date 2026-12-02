import ThreeHeights
import ClassificationTableThree
import ClassificationTableFive

/-! A direct equality from each actual tableau count to the certificate's
weighted sum of normalized path integrals. The base width n is arbitrary. -/
namespace A181199.Coefficients
open A181199.ClassTable OMA.S_oeis_a181199

theorem three_count_scaledTable (n j : ℕ) (hn : 2 ≤ n+j) :
    (ThreeRows.count (n+j):ℝ) = multinomial3 n *
      (threeWidthFactor n j * (scaledTable n j threeCoeffTable / 6)) :=
  three_count_table n j hn (Three.sum_classes _)

theorem five_scaledMatching_scaledTable (n j : ℕ) (hn : 2 ≤ n+j) :
    scaledMatching n j = widthFactor n j * (scaledTable n j coeffTable / 120) :=
  five_scaledMatching_table n j hn (Five.sum_classes _)

theorem five_count_scaledTable (n j : ℕ) (hn : 2 ≤ n+j) :
    (a (n+j):ℝ) = multinomial5 n * (widthFactor n j * (scaledTable n j coeffTable / 120)) := by
  rw [count_scaledMatching hn,five_scaledMatching_scaledTable n j hn]

#print axioms three_count_scaledTable
#print axioms five_count_scaledTable
end A181199.Coefficients
