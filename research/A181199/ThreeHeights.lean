import ComponentCoordinates
import WidthNormalization
import ThreeRows

/-! The three-row width change and the normalization common to the six
three-row classes and the 33 five-row classes. -/
namespace A181199.Coefficients
open Finset A181199.ClassTable OMA.S_oeis_a181199

noncomputable def multinomial3 (n : ℕ) : ℝ :=
  ((3*n).factorial:ℝ)/(n.factorial:ℝ)^3

noncomputable def threeWidthFactor (n j : ℕ) : ℝ :=
  ∏ q ∈ range (3*j), (((3*n:ℕ):ℝ)+q+1)

theorem three_factorial_width (n j : ℕ) :
    ((3*n).factorial:ℝ)*threeWidthFactor n j = (3*(n+j)).factorial := by
  have aux (d k : ℕ) :
      (d.factorial:ℝ) * (∏ q ∈ range k, ((d:ℝ)+q+1))=(d+k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ,←mul_assoc,ih,Nat.add_succ,Nat.factorial_succ]
      push_cast
      ring
  simpa [threeWidthFactor,Nat.mul_add] using aux (3*n) (3*j)

theorem three_count_table (n j : ℕ) (hn : 2 ≤ n+j)
    (h : ThreeRows.matchingSum (n+j-2) = integralTable (n+j-2) threeCoeffTable) :
    (ThreeRows.count (n+j):ℝ) = multinomial3 n *
      (threeWidthFactor n j * (scaledTable n j threeCoeffTable / 6)) := by
  rw [three_scaledTable n j hn, ← h, ThreeRows.three_row_expansion,
    show n+j-2+2=n+j by omega, multinomial3]
  have h1 : (n.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((3*(n+j)).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -(ThreeRows.count (n+j):ℝ) * three_factorial_width n j

theorem five_scaledMatching_table (n j : ℕ) (hn : 2 ≤ n+j)
    (h : matchingSum (n+j-2) = integralTable (n+j-2) coeffTable) :
    scaledMatching n j = widthFactor n j * (scaledTable n j coeffTable / 120) := by
  rw [scaledMatching,h,five_scaledTable n j hn]

/-- The published mixed scalar identity before denominators are cancelled. -/
theorem mixed_of_height_coordinates (n : ℕ) (hn : 7 ≤ n) (B3 B5 : ℝ)
    (h50 : (a n:ℝ)=multinomial5 n * normalized ((n:ℝ)-7) B3 B5 height5shift0)
    (h51 : (a (n+1):ℝ)=multinomial5 n * normalized ((n:ℝ)-7) B3 B5 height5shift1)
    (h30 : (ThreeRows.count n:ℝ)=multinomial3 n * normalized ((n:ℝ)-7) B3 B5 height3shift0) :
    let x : ℝ := (n:ℝ)-7
    val x mixedA * ((a (n+1):ℝ)-(a n:ℝ)) + val x mixedB*multinomial5 n +
      val x mixedC*multinomial5 n*((ThreeRows.count n:ℝ)/multinomial3 n) = 0 := by
  let x : ℝ := (n:ℝ)-7
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast hn)
  have h := certificate_mixed x (1 / val x den0) (B3 / val x den1) (B5 / val x den2)
  change val x mixedA * (normalized x B3 B5 height5shift1-normalized x B3 B5 height5shift0) +
    val x mixedB * normalized x B3 B5 unitRow + val x mixedC * normalized x B3 B5 height3shift0 = 0 at h
  rw [unit_normalized hx B3 B5,mul_one] at h
  have hm : multinomial3 n ≠ 0 := by unfold multinomial3; positivity
  dsimp only
  rw [h50,h51,h30,mul_div_cancel_left₀ _ hm]
  linear_combination multinomial5 n * h

/-- The three-row sum obeys the first-order Sun recurrence at the same reference width. -/
theorem sun_of_height_coordinates (n : ℕ) (hn : 7 ≤ n) (B3 B5 : ℝ)
    (h30 : (ThreeRows.count n:ℝ)=multinomial3 n * normalized ((n:ℝ)-7) B3 B5 height3shift0)
    (h31 : (ThreeRows.count (n+1):ℝ)=multinomial3 n * normalized ((n:ℝ)-7) B3 B5 height3shift1) :
    (2*((n:ℝ)+1)^2*(2*(n:ℝ)-1)*(2*(n:ℝ)+1)) *
      ((ThreeRows.count (n+1):ℝ)+(ThreeRows.count n:ℝ)) = (7*(n:ℝ)+1)*multinomial3 n := by
  let x : ℝ := (n:ℝ)-7
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast hn)
  have h := certificate_sun x (1 / val x den0) (B3 / val x den1) (B5 / val x den2)
  change val x sunA * (normalized x B3 B5 height3shift1+normalized x B3 B5 height3shift0) +
    val x sunB * normalized x B3 B5 unitRow = 0 at h
  have ha : val x sunA=2*((n:ℝ)+1)^2*(2*(n:ℝ)-1)*(2*(n:ℝ)+1) := by simp [sunA,val,x]; ring
  have hb : val x sunB= -(7*(n:ℝ)+1) := by simp [sunB,val,x]; ring
  rw [unit_normalized hx B3 B5,mul_one,ha,hb] at h
  rw [h30,h31]
  linear_combination multinomial3 n * h

#print axioms three_count_table
#print axioms five_scaledMatching_table
#print axioms mixed_of_height_coordinates
#print axioms sun_of_height_coordinates
end A181199.Coefficients
