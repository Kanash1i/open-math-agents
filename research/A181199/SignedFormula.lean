import Fold
import SignedChambers
import WeightedPath

namespace A181199.SignedFormula
open MeasureTheory Set A181199.Fold A181199.Volterra A181199.OrderVolume A181199.SignedChambers
open A181199.Andreief A181199.Paths
open scoped BigOperators

theorem measure_kernel {X : Type*} [MeasurableSpace X] {a b : X → ℝ}
    (p : ℕ) (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => kernel p (a x) (b x)) := by
  unfold kernel
  exact Measurable.ite (measurableSet_lt ha hb) (((hb.sub ha).pow_const p).div_const _) measurable_const

/-- The scalar endpoint integrand after expanding the determinant. -/
noncomputable def prodKernel {k : ℕ} (p : ℕ) (x y : Col k) : ℝ :=
  ∏ i, kernel p (x i) (y i)

theorem prod_bound {k p : ℕ} {x y : Col k} (hx : x ∈ cube _) (hy : y ∈ cube _) :
    ‖prodKernel p x y‖ ≤ 1 := by
  have h (i : Fin k) := kernel_in_unit p (show x i ∈ Icc 0 1 from ⟨hx.1 i,hx.2 i⟩)
    (show y i ∈ Icc 0 1 from ⟨hy.1 i,hy.2 i⟩)
  rw [prodKernel,Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => (h i).1))]
  exact Finset.prod_le_one (fun i _ => (h i).1) (fun i _ => (h i).2)

noncomputable def signedInner {k : ℕ} (p : ℕ) (y : Col k) : ℝ :=
  ∫ x in cube (Fin k), orientation x * prodKernel p x y

private theorem signed_integrable (k p : ℕ) :
    IntegrableOn (fun y : Col k => orientation y * signedInner p y) (cube (Fin k)) := by
  let S := cube (Fin k)
  have ms : MeasurableSet S := measurableSet_Icc
  have vs : volume S = 1 := cube_volume _
  let _ : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ,vs]; decide⟩
  have meas : Measurable (fun z : Col k × Col k => orientation z.2 * prodKernel p z.2 z.1) := by
    apply ((measurable_orientation k).comp measurable_snd).mul
    exact Finset.measurable_prod _ (fun i _ => measure_kernel p
      ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply i).comp measurable_fst))
  have mi : StronglyMeasurable (@signedInner k p) :=
    meas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict S)
  have hb : IntegrableOn (@signedInner k p) S := by
    apply (integrable_const (1:ℝ)).mono' mi.aestronglyMeasurable
    filter_upwards [ae_restrict_mem ms] with y hy
    have val : ∀ᵐ x ∂volume.restrict S, ‖orientation x * prodKernel p x y‖ ≤ 1 := by
      filter_upwards [orientation_bound (k:=k),ae_restrict_mem ms] with x ho hx
      rw [norm_mul]
      exact mul_le_one₀ ho (norm_nonneg _) (prod_bound hx hy)
    have := norm_setIntegral_le_of_norm_le_const_ae (by rw [vs]; decide : volume S < ⊤) val
    simpa [signedInner,Measure.real,vs,S] using this
  exact hb.bdd_mul (measurable_orientation k).aestronglyMeasurable orientation_bound

private theorem inner_alternates {k : ℕ} (p : ℕ) (y : Col k) (s : Equiv.Perm (Fin k)) :
    signedInner p (y ∘ s) = (s.sign : ℤ) * signedInner p y := by
  let B := fun x : Col k => orientation x * prodKernel p x y
  have ev (x : Col k) : orientation x * prodKernel p x (y ∘ s) =
      ((s.sign : ℤ):ℝ) * B (x ∘ ⇑s.symm) := by
    dsimp only [B,prodKernel]
    have h := Equiv.prod_comp s (fun i => kernel p (x (s.symm i)) (y i))
    simp only [Equiv.symm_apply_apply] at h
    rw [orientation_perm]
    simp only [Function.comp_apply,← h,Equiv.Perm.sign_symm]
    rcases Int.units_eq_one_or s.sign with e|e <;> simp [e]
  unfold signedInner
  simp_rw [ev]
  rw [integral_const_mul,permute_cube]

open Classical in
/-- Unordered endpoint formula. The two factors of orientation encode the
relative orders of first and last coordinates. Only scalar kernels remain. -/
theorem signed_formula (k n : ℕ) :
    (∫ y in cube (Fin k), orientation y * ∫ x in cube (Fin k), orientation x * prodKernel n x y) =
    (k.factorial:ℝ) * (((Finset.univ.filter (fun e : Fin k × Fin (n+2) ≃ Fin (k*(n+2)) =>
      Interlacing.FourDirections e)).card : ℝ) / (k*(n+2)).factorial) := by
  rw [← endpoint_formula]
  change (∫ y in cube _, orientation y * signedInner n y) = _
  rw [alternating_integral _ (signed_integrable _ _) (inner_alternates _)]
  congr 1
  apply setIntegral_congr_fun (measurable_chamber _)
  intro y hy
  let F : Fin k → ℝ → ℝ := fun i x => kernel n x (y i)
  have hF (i : Fin k) : IntegrableOn (F i) (Icc (0:ℝ) 1) := by
    apply (integrableOn_const (C:=(1:ℝ)) (hs:=isCompact_Icc.measure_lt_top.ne)).mono'
      (measure_kernel n measurable_id measurable_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx
    have h := kernel_in_unit n hx (show y i ∈ Icc 0 1 from ⟨hy.1.1 i,hy.1.2 i⟩)
    change ‖kernel n x (y i)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  have collapse := integrate_one_endpoint F hF
  have det (x : Col k) : Andreief.evalDet F x = (kernelMatrix n x y).det :=
    Matrix.det_transpose _
  simpa only [signedInner,prodKernel,F,det] using collapse.symm

/-- Explicit fifteen-term endpoint sign from the paper's matchings. -/
noncomputable def match5 (x : Col 5) : ℝ :=
  (EndpointSigns.five (x 0) (x 1) (x 2) (x 3) (x 4) : ℤ)

/-- The official count is now expressed through scalar kernels and explicit
matching signs on two unconstrained five-dimensional cubes. -/
theorem five_row_cube (n : ℕ) :
    (∫ y in cube (Fin 5), match5 y * ∫ x in cube (Fin 5), match5 x * prodKernel n x y) =
    120 * ((OMA.S_oeis_a181199.a (n+2) : ℝ) / (5*(n+2)).factorial) := by
  change _ = ((5:ℕ).factorial:ℝ)*_
  refine Eq.trans ?_ (signed_formula 5 n)
  apply integral_congr_ae
  filter_upwards [five_matchings_ae] with y hy
  change match5 y = orientation y at hy
  rw [hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [five_matchings_ae] with x hx
  change match5 x = orientation x at hx
  rw [hx]

#print axioms five_row_cube
#print axioms signed_formula
end A181199.SignedFormula
