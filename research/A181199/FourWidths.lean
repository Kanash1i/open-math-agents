import ConclusionBridge
import ClassFold5_0
import ClassFold5_1
import ClassFold5_2
import ClassFold5_3

/-! Direct application of the order-three polynomial certificate to four consecutive widths. -/
namespace A181199.Conclusion
open A181199.Coefficients A181199.ClassRatOps A181199.Folds

theorem four_widths (n : ℕ) (hn : 7≤n)
    (hm : Matches n ((n:ℝ)-7) (baseThree n) (baseFive n)) : countCoordinates n := by
  have hx : 0≤(n:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast hn)
  have eqn : (n:ℝ)=((n:ℝ)-7)+7 := by ring
  apply coordinates_of_scaledMatchings hn (baseThree n) (baseFive n)
  · exact five_row (n:=n) (j:=0) (by omega) _ _ _ (K5J0.folded n _ _ _ hx eqn hm)
  · exact five_row (n:=n) (j:=1) (by omega) _ _ _ (K5J1.folded n _ _ _ hx eqn hm)
  · exact five_row (n:=n) (j:=2) (by omega) _ _ _ (K5J2.folded n _ _ _ hx eqn hm)
  · exact five_row (n:=n) (j:=3) (by omega) _ _ _ (K5J3.folded n _ _ _ hx eqn hm)

end A181199.Conclusion
