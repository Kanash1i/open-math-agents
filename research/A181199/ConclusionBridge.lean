import ClassifiedHeights
import MixedHeightIdentity
import IntegralDAG
import ClassRatOps
import InitialResidual

/-! Transport the rational path table into the exact coordinate premises for the two official goals. -/
namespace A181199.Conclusion
open A181199.Paths A181199.Coefficients A181199.PathExpression.DAG A181199.ClassRatOps A181199.ClassTable
open OMA.S_oeis_a181199

noncomputable def baseThree (n : ℕ) := scaledShift n [-4,-4,-4]
noncomputable def baseFive (n : ℕ) := scaledShift n [-2,-2,-2,-2,-2]

theorem matches_of_oracle (n : ℕ) (hn : 7≤n)
    (h : ∀ e ∈ vertices n, A181199.PathExpression.eval (baseThree n) (baseFive n) e.2 =
      A181199.PathOracle.evaluate ((n:ℝ)-7) (baseThree n) (baseFive n) (A181199.PathOracle.oracle e.1)) :
    Matches n ((n:ℝ)-7) (baseThree n) (baseFive n) := by
  intro e he
  exact (integral_vertices n hn e he).trans (h e he)

theorem five_row {n j : ℕ} (hn : 2≤n+j) (b t : ℝ) (r : A181199.Coefficients.Row)
    (h : (widthRatio 5 n j / 120) * scaledTable n j coeffTable =
      normalized ((n:ℝ)-7) b t r) :
    scaledMatching n j = normalized ((n:ℝ)-7) b t r := by
  rw [five_scaledMatching_scaledTable n j hn,←h]
  change widthRatio 5 n j * (_ / 120) = _; ring

theorem three_row {n j : ℕ} (hn : 2≤n+j) (b t : ℝ) (r : A181199.Coefficients.Row)
    (h : (widthRatio 3 n j / 6) * scaledTable n j threeCoeffTable =
      normalized ((n:ℝ)-7) b t r) :
    (A181199.ThreeRows.count (n+j) : ℝ) = multinomial3 n * normalized ((n:ℝ)-7) b t r := by
  rw [three_count_scaledTable n j hn,←h]
  change multinomial3 n * (widthRatio 3 n j * (_ / 6)) = _; ring

theorem mixed_coordinates {n : ℕ} (hn : 7≤n) (b t : ℝ)
    (h50 : scaledMatching n 0 = normalized ((n:ℝ)-7) b t height5shift0)
    (h51 : scaledMatching n 1 = normalized ((n:ℝ)-7) b t height5shift1)
    (h30 : (A181199.ThreeRows.count n:ℝ) = multinomial3 n * normalized ((n:ℝ)-7) b t height3shift0) :
    MixedCoordinates n := by
  refine ⟨b,t,?_,?_,h30⟩
  · simpa only [Nat.add_zero,h50] using count_scaledMatching (n:=n) (j:=0) (by omega)
  · simpa only [h51] using count_scaledMatching (n:=n) (j:=1) (by omega)

end A181199.Conclusion
