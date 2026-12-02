import MixedHeightIdentity

/-! Sun's recurrence for the three-row count implies the rational H1 of the
published reduction after its change of factorial normalization. -/
namespace A181199.Coefficients

private def triM (n : ℕ) : ℚ := ((3*n).factorial:ℚ)/(n.factorial:ℚ)^3
private def triRatio (n : ℕ) : ℚ := ((5*n).factorial:ℚ)/(((3*n).factorial:ℚ)*(n.factorial:ℚ)^2)
private def block5 (q : ℚ) : ℚ := (5*q+1)*(5*q+2)*(5*q+3)*(5*q+4)

def SunCoordinates (n : ℕ) : Prop := ∃ B3 B5 : ℝ,
  (ThreeRows.count n:ℝ)=multinomial3 n * normalized ((n:ℝ)-7) B3 B5 height3shift0 ∧
  (ThreeRows.count (n+1):ℝ)=multinomial3 n * normalized ((n:ℝ)-7) B3 B5 height3shift1

private theorem sun_all (hc : ∀ n : ℕ, 7 ≤ n → SunCoordinates n) (n : ℕ) (hn : 1 ≤ n) :
    2*((n:ℚ)+1)^2*(2*(n:ℚ)-1)*(2*(n:ℚ)+1)*
      ((ThreeRows.count (n+1):ℚ)+(ThreeRows.count n:ℚ)) = (7*(n:ℚ)+1)*triM n := by
  by_cases h7 : 7 ≤ n
  · obtain ⟨B3,B5,h30,h31⟩ := hc n h7
    have h := sun_of_height_coordinates n h7 B3 B5 h30 h31
    apply Rat.cast_injective (α := ℝ)
    push_cast [triM]
    exact h
  · interval_cases n <;> simp only [Nat.reduceAdd,ThreeWidthTable.W1.value,ThreeWidthTable.W2.value,
      ThreeWidthTable.W3.value,ThreeWidthTable.W4.value,ThreeWidthTable.W5.value,
      ThreeWidthTable.W6.value,ThreeWidthTable.W7.value] <;> decide +kernel

private theorem ratio_step (n : ℕ) :
    3*((n:ℚ)+1)^2*(3*(n:ℚ)+1)*(3*(n:ℚ)+2)*triRatio (n+1) = 5*block5 n*triRatio n := by
  unfold triRatio block5
  rw [show 5*(n+1)=5*n+5 by omega, show 3*(n+1)=3*n+3 by omega]
  simp only [Nat.factorial_succ (5*n+4), Nat.factorial_succ (5*n+3), Nat.factorial_succ (5*n+2),
    Nat.factorial_succ (5*n+1),Nat.factorial_succ (5*n), Nat.factorial_succ (3*n+2),
    Nat.factorial_succ (3*n+1),Nat.factorial_succ (3*n),Nat.factorial_succ n,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h0 : (n.factorial:ℚ)≠0 := by positivity
  have h1 : ((3*n).factorial:ℚ)≠0 := by positivity
  have e1 : (3*(n:ℚ)+1)≠0 := by positivity
  have e2 : (3*(n:ℚ)+2)≠0 := by positivity
  have e3 : (3*(n:ℚ)+3)≠0 := by positivity
  have e4 : ((n:ℚ)+1)≠0 := by positivity
  field_simp
  ring

private theorem ratio_product (n : ℕ) : triRatio n * triM n = mixedX ℚ n := by
  unfold triRatio triM mixedX
  have h0 : (n.factorial:ℚ)≠0 := by positivity
  have h1 : ((3*n).factorial:ℚ)≠0 := by positivity
  field_simp

theorem official_H1_of_coordinates (hc : ∀ n : ℕ, 7 ≤ n → SunCoordinates n) :
    OMA.R_oeis_a181199_R1.H1 := by
  intro n hn
  let q : ℚ := n
  have h := sun_all hc n hn
  have reduced :
    6*(q+1)^4*(2*q-1)*(2*q+1)*(3*q+1)*(3*q+2)*(triRatio (n+1)*(ThreeRows.count (n+1):ℚ)) -
      5*block5 q*(7*q+1)*mixedX ℚ n +
      10*(q+1)^2*(2*q-1)*(2*q+1)*block5 q*(triRatio n*(ThreeRows.count n:ℚ))=0 := by
    dsimp only [q]
    linear_combination (5*block5 n*triRatio n)*h +
      (2*((n:ℚ)+1)^2*(2*(n:ℚ)-1)*(2*(n:ℚ)+1)*(ThreeRows.count (n+1):ℚ))*ratio_step n +
      (5*block5 n*(7*(n:ℚ)+1))*ratio_product n
  convert reduced using 1
  dsimp [q,mixedX,triRatio,block5,ThreeRows.count,A181199.Interlacing.FourDirections]
  ring

#print axioms official_H1_of_coordinates
end A181199.Coefficients
