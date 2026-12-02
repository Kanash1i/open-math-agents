import RawNetworks
import NetworkReduction

/-! Endpoint expansion for the three-row count occurring in the mixed-height identity. -/
namespace A181199.ThreeRows
open A181199.Fold A181199.Volterra A181199.OrderVolume A181199.SignedChambers
open A181199.SignedFormula A181199.MatchingExpansion A181199.EndpointSigns
open Set MeasureTheory

open Classical in
noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : Fin 3 × Fin n ≃ Fin (3*n) => Interlacing.FourDirections e)).card

noncomputable def sign (x : Col 3) : ℝ := (triple (x 0) (x 1) (x 2) : ℤ)

theorem sign_ae : ∀ᵐ x : Col 3 ∂volume.restrict (cube (Fin 3)), sign x = orientation x := by
  rw [ae_restrict_iff' (show MeasurableSet (cube (Fin 3)) from measurableSet_Icc)]
  filter_upwards [ae_injective (Fin 3)] with x hi hc
  obtain ⟨s,hs⟩ := exists_chamber (Equiv.refl (Fin 3)) hi hc
  rw [sign,three_in_chamber hs,orientation_in_chamber hs]

def terms : Fin 4 → Term 3 := ![
  ⟨-1,[]⟩, ⟨2,[(0,1)]⟩, ⟨-2,[(0,2)]⟩, ⟨2,[(1,2)]⟩]

theorem sign_as_sum (x : Col 3) :
    sign x = ∑ i, (terms i).coeff * linkWeight (terms i) x := by
  simp only [sign,triple,Int.cast_sub,Int.cast_add,cmp_eq_kernel]
  simp [terms,Fin.sum_univ_succ,linkWeight]
  ring

theorem three_row_cube (n : ℕ) :
    (∫ y in cube (Fin 3), sign y * ∫ x in cube (Fin 3), sign x * prodKernel n x y) =
    6 * ((count (n+2):ℝ) / (3*(n+2)).factorial) := by
  change _ = ((3:ℕ).factorial:ℝ) * _
  refine Eq.trans ?_ (signed_formula 3 n)
  apply integral_congr_ae
  filter_upwards [sign_ae] with y hy
  rw [hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [sign_ae] with x hx
  rw [hx]

noncomputable def matchingSum (d : ℕ) : ℝ :=
  ∑ t : Fin 4, ∑ s : Fin 4, ((terms t).coeff:ℝ) * (terms s).coeff *
    termIntegral d (terms s) (terms t)

theorem three_row_expansion (d : ℕ) :
    matchingSum d = 6 * ((count (d+2):ℝ) / (3*(d+2)).factorial) :=
  (expand_terms d terms sign sign_as_sum).trans (three_row_cube d)

end A181199.ThreeRows
