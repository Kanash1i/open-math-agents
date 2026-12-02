import FourWidths
import CertifiedMatches

/-! An additional direct check using the four five-row coordinate columns. -/
namespace A181199.Proof
open A181199.Conclusion A181199.Coefficients

/-- The original recurrence follows directly from the four neighboring widths
and the six finite starting checks. This proof term uses the order-three certificate. -/
theorem recurrence_four_widths : type_of% @OMA.S_oeis_a181199.main :=
  recurrence_of_large_coordinates (fun n hn => four_widths n hn (actual_matches n hn))

end A181199.Proof
