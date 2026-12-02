import ConclusionBridge
import SunHeightIdentity
import ClassFold3_0
import ClassFold3_1
import ClassFold5_0
import ClassFold5_1

namespace A181199.Conclusion
open A181199.Coefficients A181199.ClassRatOps A181199.Folds

private theorem bounds (n : ℕ) (hn : 7≤n) : 0 ≤ (n:ℝ)-7 ∧ (n:ℝ) = ((n:ℝ)-7)+7 :=
  ⟨sub_nonneg.mpr (by exact_mod_cast hn),by ring⟩

theorem sun_coordinates_of_matches (n : ℕ) (hn : 7≤n)
    (hm : Matches n ((n:ℝ)-7) (baseThree n) (baseFive n)) : SunCoordinates n := by
  obtain ⟨hx,eqn⟩ := bounds n hn
  refine ⟨baseThree n,baseFive n,?_,?_⟩
  · simpa only [Nat.add_zero] using three_row (n:=n) (j:=0) (by omega) _ _ _
      (K3J0.folded n _ _ _ hx eqn hm)
  · exact three_row (n:=n) (j:=1) (by omega) _ _ _ (K3J1.folded n _ _ _ hx eqn hm)

theorem mixed_coordinates_of_matches (n : ℕ) (hn : 7≤n)
    (hm : Matches n ((n:ℝ)-7) (baseThree n) (baseFive n)) : MixedCoordinates n := by
  obtain ⟨hx,eqn⟩ := bounds n hn
  apply mixed_coordinates hn (baseThree n) (baseFive n)
  · exact five_row (n:=n) (j:=0) (by omega) _ _ _ (K5J0.folded n _ _ _ hx eqn hm)
  · exact five_row (n:=n) (j:=1) (by omega) _ _ _ (K5J1.folded n _ _ _ hx eqn hm)
  · simpa only [Nat.add_zero] using three_row (n:=n) (j:=0) (by omega) _ _ _
      (K3J0.folded n _ _ _ hx eqn hm)


end A181199.Conclusion
