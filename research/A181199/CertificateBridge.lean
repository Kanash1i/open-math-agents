import CoordinateCertificate
import OMAStatements.S_oeis_a181199

/-! Exact bridge from the four analytic coordinate rows to the desk's original
integer recurrence. The external statement is used only for definitions and its type. -/
namespace A181199.Coefficients

open OMA.S_oeis_a181199

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The four factored polynomials, in the order printed in the published statement. -/
def officialResidual {R : Type*} [CommRing R] (n y0 y1 y2 y3 : R) : R :=
  3*(n + 2)^2*(2*n + 3)*(2*n + 5)^2*(3*n + 7)*(3*n + 8)*(4*n + 9)*(4*n + 11)*(137855872*n^11 + 860969696*n^10 + 2047036856*n^9 + 2032587274*n^8 - 24192441*n^7 - 1894061166*n^6 - 1671661480*n^5 - 524330624*n^4 + 36004789*n^3 + 62751860*n^2 + 13865604*n + 927360)*(n + 3)^4*y3
  - (n + 2)^2*(2*n + 3)*(717088749346816*n^21 + 14962008250398720*n^20 + 139665528127686656*n^19 + 760770273998231808*n^18 + 2616700630350746208*n^17 + 5556799141672247640*n^16 + 5462710847171622988*n^15 - 6080171043591548610*n^14 - 31771892184486994333*n^13 - 54791308745183340309*n^12 - 46634308960957698567*n^11 - 1215620047630796049*n^10 + 48833460779191449763*n^9 + 65692918122110754573*n^8 + 47097079083848116511*n^7 + 19628106098287909191*n^6 + 3499276436019940446*n^5 - 850259283025327524*n^4 - 685802053101717288*n^3 - 180089041888657440*n^2 - 22603977271411200*n - 1104708217536000)*y2
  - 15*(2*n + 1)*(5*n + 6)*(5*n + 7)*(5*n + 8)*(5*n + 9)*(9113927409664*n^19 + 166164038596608*n^18 + 1357324488921088*n^17 + 6541981632511232*n^16 + 20586994844739808*n^15 + 44061606220301336*n^14 + 64302800289940820*n^13 + 61042725728660150*n^12 + 30740208891967721*n^11 - 3351043407516635*n^10 - 17410620603191989*n^9 - 12634296322883951*n^8 - 4487751704725767*n^7 - 793918042456325*n^6 - 54713722756179*n^5 + 42448206362469*n^4 + 50327965592874*n^3 + 21777752002716*n^2 + 4014999151560*n + 257403484800)*y1
  + 25*(2*n - 1)^2*(2*n + 1)*(4*n - 1)*(4*n + 1)*(5*n + 1)*(5*n + 2)*(5*n + 3)*(5*n + 4)*(5*n + 6)*(5*n + 7)*(5*n + 8)*(5*n + 9)*(137855872*n^11 + 2377384288*n^10 + 18238806776*n^9 + 81945774178*n^8 + 238738633847*n^7 + 471293180347*n^6 + 638861237719*n^5 + 588363536007*n^4 + 354332674386*n^3 + 128320688700*n^2 + 23068181160*n + 1077753600)*y0

theorem original_polynomials {R : Type*} [CommRing R] (x a b c d : R) :
    officialResidual (x+7) a b c d =
    val x p0 * a + val x p1 * b + val x p2 * c + val x p3 * d := by
  simp only [officialResidual,p0,p1,p2,p3,val]
  push_cast
  ring

private theorem val_nonneg {q : Poly} (h : q.all (fun z => decide (0 ≤ z)) = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ val x q := by
  induction q with
  | nil => simp [val]
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

private theorem val_pos {q : Poly} (h : match q with
    | [] => False
    | a :: t => 0 < a ∧ t.all (fun z => decide (0 ≤ z)) = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < val x q := by
  cases q with
  | nil => contradiction
  | cons a as => exact add_pos_of_pos_of_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (val_nonneg h.2 hx))

theorem denominators_pos (x : ℝ) (hx : 0 ≤ x) :
    0 < val x den0 ∧ 0 < val x den1 ∧ 0 < val x den2 :=
  ⟨val_pos (by unfold den0; decide +kernel) hx,
   val_pos (by unfold den1; decide +kernel) hx,
   val_pos (by unfold den2; decide +kernel) hx⟩

/-- Divide out the three common column denominators and reinsert the two path bases. -/
noncomputable def normalized (x B3 B5 : ℝ) : Row → ℝ :=
  linearValue x (1 / val x den0) (B3 / val x den1) (B5 / val x den2)

theorem unit_normalized {x : ℝ} (hx : 0 ≤ x) (B3 B5 : ℝ) :
    normalized x B3 B5 unitRow = 1 := by
  have h := (denominators_pos x hx).1.ne'
  simp [normalized,unitRow,linearValue,val,h]

noncomputable def multinomial5 (n : ℕ) : ℝ :=
  ((5*n).factorial : ℝ) / (n.factorial : ℝ)^5

/-- The analytic obligation left by the polynomial proof. Both bases are shared
by all four widths at the same reference n. -/
def countCoordinates (n : ℕ) : Prop :=
  let x : ℝ := (n:ℝ)-7
  ∃ B3 B5 : ℝ,
    (a n:ℝ) = multinomial5 n * normalized x B3 B5 height5shift0 ∧
    (a (n+1):ℝ) = multinomial5 n * normalized x B3 B5 height5shift1 ∧
    (a (n+2):ℝ) = multinomial5 n * normalized x B3 B5 height5shift2 ∧
    (a (n+3):ℝ) = multinomial5 n * normalized x B3 B5 height5shift3

theorem at_width_of_coordinates (n : ℕ) (coords : countCoordinates n) :
    officialResidual (n:ℤ) (a n:ℤ) (a (n+1):ℤ) (a (n+2):ℤ) (a (n+3):ℤ) = 0 := by
  let x : ℝ := (n:ℝ)-7
  obtain ⟨B3,B5,h0,h1,h2,h3⟩ := coords
  have hz : officialResidual (n:ℝ) (a n:ℝ) (a (n+1):ℝ) (a (n+2):ℝ) (a (n+3):ℝ) = 0 := by
    rw [show (n:ℝ) = x+7 by dsimp [x]; ring,original_polynomials,h0,h1,h2,h3]
    dsimp only [normalized]
    linear_combination multinomial5 n *
      certificate_main x (1 / val x den0) (B3 / val x den1) (B5 / val x den2)
  unfold officialResidual at hz ⊢
  exact_mod_cast hz

/-- The exact official claim follows once the first six widths and the path-to-count
formula from width seven onward are supplied. -/
theorem recurrence_of_coordinates
    (small : ∀ n : ℕ, 1 ≤ n → n < 7 →
      officialResidual (n:ℤ) (a n:ℤ) (a (n+1):ℤ) (a (n+2):ℤ) (a (n+3):ℤ) = 0)
    (large : ∀ n : ℕ, 7 ≤ n → countCoordinates n) : type_of% @OMA.S_oeis_a181199.main := by
  intro n hn
  by_cases h : n < 7
  · exact small n hn h
  · exact at_width_of_coordinates n (large n (by omega))

#print axioms original_polynomials
#print axioms at_width_of_coordinates
#print axioms recurrence_of_coordinates
end A181199.Coefficients
