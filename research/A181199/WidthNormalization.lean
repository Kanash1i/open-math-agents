import MatchingExpansion
import CertificateBridge

/-! The global factorial factors connecting the five-row signed matching integral
at width n+j to the coordinates of a single reference width n. -/
namespace A181199.Coefficients
open Finset A181199.MatchingExpansion OMA.S_oeis_a181199

/-- Rising factorial (5n+5j)! / (5n)!, with no division in the definition. -/
noncomputable def widthFactor (n j : ℕ) : ℝ :=
  ∏ q ∈ range (5*j), (((5*n:ℕ):ℝ)+q+1)

theorem factorial_width (n j : ℕ) :
    ((5*n).factorial:ℝ) * widthFactor n j = (5*(n+j)).factorial := by
  have aux (d k : ℕ) :
      (d.factorial:ℝ) * (∏ q ∈ range k, ((d:ℝ)+q+1))=(d+k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ,←mul_assoc,ih,Nat.add_succ,Nat.factorial_succ]
      push_cast
      ring
  simpa [widthFactor,Nat.mul_add] using aux (5*n) (5*j)

noncomputable def matchingSum (d : ℕ) : ℝ :=
  ∑ t : Fin 26, ∑ s : Fin 26, ((terms t).coeff:ℝ) * (terms s).coeff * termIntegral d (terms s) (terms t)

noncomputable def scaledMatching (n j : ℕ) : ℝ :=
  widthFactor n j * ((n.factorial:ℝ)^5 * matchingSum (n+j-2) / 120)

theorem count_scaledMatching {n j : ℕ} (hn : 2 ≤ n+j) :
    (a (n+j):ℝ) = multinomial5 n * scaledMatching n j := by
  have h := five_row_expansion (n+j-2)
  have hwidth : n+j-2+2=n+j := by omega
  change matchingSum (n+j-2) = 120*((a (n+j-2+2):ℝ) / (5*(n+j-2+2)).factorial) at h
  rw [hwidth] at h
  rw [multinomial5,scaledMatching,h]
  have h1 : (n.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((5*(n+j)).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -(a (n+j):ℝ) * factorial_width n j

/-- This isolates the four identities needed from component classification and the coefficient table. -/
theorem coordinates_of_scaledMatchings {n : ℕ} (hn : 7 ≤ n) (B3 B5 : ℝ)
    (h0 : scaledMatching n 0 = normalized ((n:ℝ)-7) B3 B5 height5shift0)
    (h1 : scaledMatching n 1 = normalized ((n:ℝ)-7) B3 B5 height5shift1)
    (h2 : scaledMatching n 2 = normalized ((n:ℝ)-7) B3 B5 height5shift2)
    (h3 : scaledMatching n 3 = normalized ((n:ℝ)-7) B3 B5 height5shift3) : countCoordinates n := by
  refine ⟨B3,B5,?_,?_,?_,?_⟩
  · simpa [h0] using count_scaledMatching (n := n) (j := 0) (by omega)
  · simpa [h1] using count_scaledMatching (n := n) (j := 1) (by omega)
  · simpa [h2] using count_scaledMatching (n := n) (j := 2) (by omega)
  · simpa [h3] using count_scaledMatching (n := n) (j := 3) (by omega)

#print axioms count_scaledMatching
#print axioms coordinates_of_scaledMatchings
end A181199.Coefficients
