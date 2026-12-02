import ThreeHeights
import ThreeWidthTable
import WidthTable
import OMAReductions.R_oeis_a181199_R1

/-! Exact realization of the mixed-height identity as the rational hypothesis of the
published reduction, including its six exceptional starting widths. -/
namespace A181199.Coefficients
open OMA.S_oeis_a181199

def mixedExpression {R : Type*} [CommRing R] (x y u v : R) : R :=
  (24*(x + 1)^4*(2*x - 1)^2*(2*x + 1)^2*(3*x + 1)*(3*x + 2)*(4*x - 1)*(4*x + 1)*(4*x + 3))*y - (12608*x^9 + 55376*x^8 + 107088*x^7 + 131892*x^6 + 126792*x^5 + 58923*x^4 + 463*x^3 - 7385*x^2 - 1791*x - 126)*u - (-4*(x + 1)^2*(2*x - 1)*(2*x + 1)*(25216*x^8 + 9888*x^7 - 14496*x^6 + 11208*x^5 + 23832*x^4 + 7383*x^3 - 1522*x^2 - 939*x - 90))*v

private theorem mixedExpression_polys (x y u v : ℝ) : mixedExpression (x+7) y u v =
    val x mixedA*y + val x mixedB*u + val x mixedC*v := by
  simp [mixedExpression,mixedA,mixedB,mixedC,val]
  ring

noncomputable def mixedX (R : Type*) [DivisionRing R] (n : ℕ) : R :=
  ((5*n).factorial:R)/(n.factorial:R)^5

noncomputable def mixedT (R : Type*) [DivisionRing R] (n : ℕ) : R :=
  ((5*n).factorial:R)/(((3*n).factorial:R)*(n.factorial:R)^2)*(ThreeRows.count n:R)

private theorem mixedT_real (n : ℕ) : mixedT ℝ n = multinomial5 n*((ThreeRows.count n:ℝ)/multinomial3 n) := by
  unfold mixedT multinomial5 multinomial3
  have h : (n.factorial:ℝ)≠0 := by positivity
  have g : ((3*n).factorial:ℝ)≠0 := by positivity
  field_simp

/-- These three evaluations suffice to discharge the literal hypothesis H2. -/
def MixedCoordinates (n : ℕ) : Prop := ∃ B3 B5 : ℝ,
  (a n:ℝ)=multinomial5 n * normalized ((n:ℝ)-7) B3 B5 height5shift0 ∧
  (a (n+1):ℝ)=multinomial5 n * normalized ((n:ℝ)-7) B3 B5 height5shift1 ∧
  (ThreeRows.count n:ℝ)=multinomial3 n * normalized ((n:ℝ)-7) B3 B5 height3shift0

private theorem mixed_large (n : ℕ) (hn : 7 ≤ n) (hc : MixedCoordinates n) :
    mixedExpression (n:ℚ) ((a (n+1):ℚ)-a n) (mixedX ℚ n) (mixedT ℚ n) = 0 := by
  obtain ⟨B3,B5,h50,h51,h30⟩ := hc
  have h := mixed_of_height_coordinates n hn B3 B5 h50 h51 h30
  have key : mixedExpression (n:ℝ) ((a (n+1):ℝ)-a n) (mixedX ℝ n) (mixedT ℝ n) = 0 := by
    conv_lhs => arg 1; rw [show (n:ℝ)=((n:ℝ)-7)+7 by ring]
    rw [mixedExpression_polys,mixedT_real]
    simpa only [mul_assoc,mixedX,multinomial5] using h
  apply Rat.cast_injective (α := ℝ)
  push_cast [mixedExpression,mixedX,mixedT]
  exact key

private theorem mixed_small (n : ℕ) (hn : 1 ≤ n) (h7 : n < 7) :
    mixedExpression (n:ℚ) ((a (n+1):ℚ)-a n) (mixedX ℚ n) (mixedT ℚ n) = 0 := by
  interval_cases n <;> simp only [mixedX,mixedT,Nat.reduceAdd,FiveRowPrefixes.W1.value, ThreeWidthTable.W1.value, FiveRowPrefixes.W2.value, ThreeWidthTable.W2.value, FiveRowPrefixes.W3.value, ThreeWidthTable.W3.value, FiveRowPrefixes.W4.value, ThreeWidthTable.W4.value, FiveRowPrefixes.W5.value, ThreeWidthTable.W5.value, FiveRowPrefixes.W6.value, ThreeWidthTable.W6.value, FiveRowPrefixes.W7.value] <;> decide +kernel

theorem official_H2_of_coordinates (hc : ∀ n : ℕ, 7 ≤ n → MixedCoordinates n) :
    OMA.R_oeis_a181199_R1.H2 := by
  intro n hn
  have h : mixedExpression (n:ℚ) ((a (n+1):ℚ)-a n) (mixedX ℚ n) (mixedT ℚ n) = 0 := by
    by_cases h7 : 7 ≤ n
    · exact mixed_large n h7 (hc n h7)
    · exact mixed_small n hn (by omega)
  convert h using 1
  unfold mixedExpression mixedX mixedT ThreeRows.count
  congr! 12

#print axioms mixed_small
#print axioms official_H2_of_coordinates
end A181199.Coefficients
