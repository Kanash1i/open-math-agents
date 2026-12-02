import WidthTable
import CertificateBridge

/-! Exact recurrence checks for the six initial indices in the coefficient bridge. -/
namespace A181199.Coefficients
open OMA.S_oeis_a181199 FiveRowPrefixes

theorem initial_residual (n : ℕ) (hn : 1≤n) (hn' : n<7) :
    officialResidual (n:ℤ) (a n:ℤ) (a (n+1):ℤ) (a (n+2):ℤ) (a (n+3):ℤ) = 0 := by
  interval_cases n <;>
    simp only [Nat.reduceAdd,W1.value,W2.value,W3.value,W4.value,W5.value,W6.value,
      W7.value,W8.value,W9.value] <;> decide +kernel

/-- The finite-width hypothesis is discharged by the prefix certificates. -/
theorem recurrence_of_large_coordinates
    (large : ∀ n : ℕ, 7 ≤ n → countCoordinates n) : type_of% @OMA.S_oeis_a181199.main :=
  recurrence_of_coordinates initial_residual large

#print axioms initial_residual
#print axioms recurrence_of_large_coordinates
end A181199.Coefficients
