import HeightConsequences
import CertifiedMatches

/-! End-to-end proofs of both existing reduced goals and the five-row integer recurrence.

Christoph Koutschan proposed the recurrence. The mathematical proof via Volterra kernels,
endpoint matchings and normalized path integrals is due to minimumnz. The finite integer
data and rational-function coordinates in this Lean development follow that certificate.
-/
namespace A181199.Proof
open A181199.Conclusion A181199.Coefficients A181199.ClassRatOps

/-- The normalized three-row recurrence of the merged reduction. -/
theorem three_rows : OMA.R_oeis_a181199_R1.H1 := 
  official_H1_of_coordinates (fun n hn => sun_coordinates_of_matches n hn (actual_matches n hn))

/-- The mixed three- and five-row recurrence of the merged reduction. -/
theorem mixed_heights : OMA.R_oeis_a181199_R1.H2 := 
  official_H2_of_coordinates (fun n hn => mixed_coordinates_of_matches n hn (actual_matches n hn))

/-- Christoph Koutschan's order-three polynomial recurrence, with the official integer tableau count. -/
theorem recurrence : type_of% @OMA.S_oeis_a181199.main := OMA.R_oeis_a181199_R1.main three_rows mixed_heights

end A181199.Proof
