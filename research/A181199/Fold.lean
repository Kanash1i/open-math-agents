import ColumnIntegrals

namespace A181199.Fold

open MeasureTheory Set
open A181199.Interlacing A181199.Volterra A181199.OrderVolume A181199.Andreief A181199.ColumnIntegrals
open scoped BigOperators

noncomputable section
variable {r : ℕ}
abbrev Col (r : ℕ) := Fin r → ℝ

open Classical in
/-- Kernel indicator even away from the ordered chamber. -/
def edge (x y : Col r) : ℝ := if Interlaces x y then 1 else 0

private theorem edge_meas {S : Type*} [MeasurableSpace S] {x y : S → Col r}
    (hx : Measurable x) (hy : Measurable y) : Measurable (fun s => edge (x s) (y s)) := by
  unfold edge
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Interlaces, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hm := measurableSet_lt ((measurable_pi_apply i).comp hx) ((measurable_pi_apply j).comp hy)
  by_cases h : i ≤ j
  · simpa [h] using hm
  · simp only [h, iff_false, not_lt]
    exact measurableSet_le ((measurable_pi_apply j).comp hy) ((measurable_pi_apply i).comp hx)

private theorem edge_eq_det {x y : Col r} (hx : StrictMono x) (hy : StrictMono y) :
    edge x y = (kernelMatrix 0 x y).det := by
  rw [← cast_step_det, det_stepMatrix _ _ hx.monotone hy.monotone]
  by_cases h : Interlaces x y <;> simp [h, edge]

private theorem edge_norm (x y : Col r) : ‖edge x y‖ ≤ 1 := by
  unfold edge
  split <;> simp

instance (r : ℕ) : IsFiniteMeasure (columnMeasure r) := by
  constructor
  rw [columnMeasure, Measure.restrict_apply_univ, chamber_volume]
  finiteness

private theorem ae_ordered (r : ℕ) :
    ∀ᵐ x ∂(columnMeasure r), x ∈ chamber (Equiv.refl (Fin r)) :=
  ae_restrict_mem (measurable_chamber _)

/-- Split off the last coordinate under the finite product measure. -/
private theorem split_last {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (f : (Fin (n+1) → X) → ℝ) (hf : Integrable f (Measure.pi fun _ => μ)) :
    (∫ z, f z ∂(Measure.pi fun _ => μ)) =
      ∫ y, ∫ z : Fin n → X, f (Fin.snoc z y) ∂(Measure.pi fun _ => μ) ∂μ := by
  let g := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (Fin.last n)).symm
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm
  have hg : Integrable (fun u => f (g u)) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    (hp.integrable_comp_emb g.measurableEmbedding).mpr hf
  rw [← hp.integral_comp' f, integral_prod _ hg]
  simp [g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]

/-- Split off the first coordinate under the finite product measure. -/
private theorem split_first {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (f : (Fin (n+1) → X) → ℝ) (hf : Integrable f (Measure.pi fun _ => μ)) :
    (∫ z, f z ∂(Measure.pi fun _ => μ)) =
      ∫ x, ∫ z : Fin n → X, f (Fin.cons x z) ∂(Measure.pi fun _ => μ) ∂μ := by
  let g := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have hg : Integrable (fun u => f (g u)) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    (hp.integrable_comp_emb g.measurableEmbedding).mpr hf
  rw [← hp.integral_comp' f, integral_prod _ hg]
  simp [g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]

/-- Product of the step indicators along a chain with fixed endpoints. -/
def middle : (n : ℕ) → Col r → (Fin n → Col r) → Col r → ℝ
  | 0, x, _, y => edge x y
  | n+1, x, z, y => middle n x (fun i => z i.castSucc) (z (Fin.last n)) * edge (z (Fin.last n)) y

private theorem middle_meas {S : Type*} [MeasurableSpace S] (n : ℕ)
    {x y : S → Col r} {z : S → Fin n → Col r}
    (hx : Measurable x) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun s => middle n (x s) (z s) (y s)) := by
  induction n generalizing y with
  | zero => exact edge_meas hx hy
  | succ n ih =>
    have hzs : Measurable (fun s (i : Fin n) => z s i.castSucc) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.castSucc).comp hz)
    have hlast : Measurable (fun s => z s (Fin.last n)) := (measurable_pi_apply _).comp hz
    exact (ih hzs hlast).mul (edge_meas hlast hy)

private theorem middle_norm (n : ℕ) (x : Col r) (z : Fin n → Col r) (y : Col r) :
    ‖middle n x z y‖ ≤ 1 := by
  induction n generalizing y with
  | zero => exact edge_norm x y
  | succ n ih =>
    rw [middle, norm_mul]
    exact mul_le_one₀ (ih _ _) (norm_nonneg _) (edge_norm _ _)

/-- Fubini followed by ordered Andréief eliminates all intermediate columns. -/
theorem middle_integral (n : ℕ) (x y : Col r)
    (hx : x ∈ chamber (Equiv.refl (Fin r))) (hy : y ∈ chamber (Equiv.refl (Fin r))) :
    (∫ z : Fin n → Col r, middle n x z y ∂(Measure.pi fun _ => columnMeasure r)) =
      (kernelMatrix n x y).det := by
  induction n generalizing y with
  | zero =>
    simpa [middle, MeasureTheory.integral_const, measureReal_def, Measure.pi_univ] using edge_eq_det hx.2 hy.2
  | succ n ih =>
    have hi : Integrable (fun z : Fin (n+1) → Col r => middle (n+1) x z y)
        (Measure.pi fun _ => columnMeasure r) :=
      Integrable.of_bound (middle_meas _ measurable_const measurable_id measurable_const).aestronglyMeasurable
        1 (ae_of_all _ (fun z => middle_norm _ _ z _))
    rw [split_last _ n _ hi, ← collapse_column n x y hx.1.1 hy.1.2]
    apply integral_congr_ae
    filter_upwards [ae_ordered r] with b hb
    simp only [middle, Fin.snoc_last, Fin.snoc_castSucc, integral_mul_const, ih _ hb, edge_eq_det hb.2 hy.2]

private def edgeProduct {n : ℕ} (z : Fin (n+1) → Col r) : ℝ :=
  ∏ j : Fin n, edge (z j.castSucc) (z j.succ)

private theorem edgeProduct_middle (n : ℕ) (z : Fin (n+2) → Col r) :
    edgeProduct z = middle n (z 0) (fun i => z i.succ.castSucc) (z (Fin.last (n+1))) := by
  induction n with
  | zero => simp [edgeProduct, middle]
  | succ n ih =>
    have eq : edgeProduct z = edgeProduct (fun i => z i.castSucc) *
        edge (z (Fin.last (n+1)).castSucc) (z (Fin.last (n+2))) :=
      Fin.prod_univ_castSucc _
    rw [eq, ih, middle]
    rfl

private theorem integral_edgeProduct (n : ℕ) :
    (∫ z : Fin (n+2) → Col r, edgeProduct z ∂Measure.pi (fun _ => columnMeasure r)) =
      ∫ y, ∫ x, (kernelMatrix n x y).det ∂columnMeasure r ∂columnMeasure r := by
  have intg {S : Type} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
      {z : S → Fin (n+2) → Col r} (hz : Measurable z) :
      Integrable (fun s => edgeProduct (z s)) ν := by
    simp_rw [edgeProduct_middle]
    apply Integrable.of_bound _ 1 (ae_of_all _ (fun s => middle_norm _ _ _ _))
    apply Measurable.aestronglyMeasurable
    exact middle_meas _ ((measurable_pi_apply _).comp hz)
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ.castSucc).comp hz))
      ((measurable_pi_apply _).comp hz)
  have hfull : Integrable (fun z : Fin (n+2) → Col r => edgeProduct z) (Measure.pi fun _ => columnMeasure r) :=
    intg (z := id) _ measurable_id
  rw [split_last (columnMeasure r) (n+1) edgeProduct hfull]
  apply integral_congr_ae
  filter_upwards [ae_ordered r] with y hy
  have hsnoc : Measurable (fun z : Fin (n+1) → Col r => Fin.snoc (α := fun _ => Col r) z y) := by
    apply measurable_pi_lambda
    intro j
    cases j using Fin.lastCases with
    | last => simp
    | cast j => simpa using (measurable_pi_apply j : Measurable (fun z : Fin (n+1) → Col r => z j))
  have hslice : Integrable (fun z : Fin (n+1) → Col r => edgeProduct (Fin.snoc (α := fun _ => Col r) z y)) (Measure.pi fun _ => columnMeasure r) :=
    intg _ hsnoc
  rw [split_first (columnMeasure r) n (fun z => edgeProduct (Fin.snoc (α := fun _ => Col r) z y)) hslice]
  apply integral_congr_ae
  filter_upwards [ae_ordered r] with x hx
  rw [← middle_integral n x y hx hy]
  apply integral_congr_ae
  filter_upwards with z
  rw [edgeProduct_middle]
  simp
  congr 1
  funext i
  change Fin.snoc (α := fun _ => Col r) (Fin.cons (α := fun _ => Col r) x z) y i.succ.castSucc = z i
  rw [Fin.snoc_castSucc, Fin.cons_succ]

open Classical in
/-- All internal columns are eliminated: a normalized rectangular tableau
count equals the double integral of a single Volterra determinant over its
ordered boundary columns. This includes heights three and five. -/
theorem endpoint_formula (r n : ℕ) :
    (∫ y in chamber (Equiv.refl (Fin r)), ∫ x in chamber (Equiv.refl (Fin r)),
      (kernelMatrix n x y).det) =
    ((Finset.univ.filter (fun e : Fin r × Fin (n+2) ≃ Fin (r*(n+2)) =>
      FourDirections e)).card : ℝ) / (r*(n+2)).factorial := by
  calc
    _ = ∫ z : Fin (n+2) → Col r, edgeProduct z ∂Measure.pi (fun _ => columnMeasure r) :=
      (integral_edgeProduct n).symm
    _ = ∫ z : Fin (n+2) → Col r, pathProduct z ∂Measure.pi (fun _ => columnMeasure r) := by
      apply integral_congr_ae
      have he : ∀ᵐ z ∂Measure.pi (fun _ : Fin (n+2) => columnMeasure r),
          ∀ i, z i ∈ chamber (Equiv.refl (Fin r)) :=
        ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n+2) => columnMeasure r) (i := i) (ae_ordered r))
      filter_upwards [he] with z hz
      exact Finset.prod_congr rfl (fun j _ => edge_eq_det (hz j.castSucc).2 (hz j.succ).2)
    _ = _ := (by_columns r (n+1)).trans (integrated_weight r (n+1))

/-- Endpoint-only integral for precisely the official sequence A181199. -/
theorem official_endpoint_formula (n : ℕ) :
    (∫ y in chamber (Equiv.refl (Fin 5)), ∫ x in chamber (Equiv.refl (Fin 5)),
      (kernelMatrix n x y).det) =
    (OMA.S_oeis_a181199.a (n+2) : ℝ) / (5*(n+2)).factorial :=
  endpoint_formula 5 n

end
end A181199.Fold
