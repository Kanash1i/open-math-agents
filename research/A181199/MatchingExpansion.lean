import SignedFormula

/-! The two five-row endpoint Pfaffians expand into 26 distinct monomials
each. This checked expansion counts the ordered edge comparisons before any
variable is integrated out. -/
namespace A181199.MatchingExpansion
open MeasureTheory Set A181199.Volterra A181199.OrderVolume A181199.SignedFormula
open A181199.EndpointSigns A181199.Fold A181199.Paths

structure Term (k : ℕ) where
  coeff : ℤ
  edges : List (Fin k × Fin k)

def terms : Fin 26 → Term 5 := ![
  ⟨1,[]⟩,
  ⟨-2,[(0,1)]⟩,
  ⟨4,[(0,1),(2,3)]⟩,
  ⟨-4,[(0,1),(2,4)]⟩,
  ⟨4,[(0,1),(3,4)]⟩,
  ⟨2,[(0,2)]⟩,
  ⟨-4,[(0,2),(1,3)]⟩,
  ⟨4,[(0,2),(1,4)]⟩,
  ⟨-4,[(0,2),(3,4)]⟩,
  ⟨-2,[(0,3)]⟩,
  ⟨4,[(0,3),(1,2)]⟩,
  ⟨-4,[(0,3),(1,4)]⟩,
  ⟨4,[(0,3),(2,4)]⟩,
  ⟨2,[(0,4)]⟩,
  ⟨-4,[(0,4),(1,2)]⟩,
  ⟨4,[(0,4),(1,3)]⟩,
  ⟨-4,[(0,4),(2,3)]⟩,
  ⟨-2,[(1,2)]⟩,
  ⟨4,[(1,2),(3,4)]⟩,
  ⟨2,[(1,3)]⟩,
  ⟨-4,[(1,3),(2,4)]⟩,
  ⟨-2,[(1,4)]⟩,
  ⟨4,[(1,4),(2,3)]⟩,
  ⟨-2,[(2,3)]⟩,
  ⟨2,[(2,4)]⟩,
  ⟨-2,[(3,4)]⟩]

noncomputable def linkWeight {k : ℕ} (s : Term k) (x : Col k) : ℝ :=
  (s.edges.map (fun e => kernel 0 (x e.1) (x e.2))).prod

theorem cmp_eq_kernel (a b : ℝ) : ((cmp a b:ℤ):ℝ) = 2*kernel 0 a b - 1 := by
  by_cases h : a<b <;> norm_num [EndpointSigns.cmp,kernel,h]

set_option maxHeartbeats 1000000 in
theorem match5_as_sum (x : Col 5) :
    match5 x = ∑ i, (terms i).coeff * linkWeight (terms i) x := by
  simp only [match5, five, four, Int.cast_sub, Int.cast_mul, Int.cast_add, cmp_eq_kernel]
  simp [terms,Fin.sum_univ_succ,linkWeight]
  ring

theorem links_meas {k : ℕ} (s : Term k) : Measurable (linkWeight s) := by
  unfold linkWeight
  induction s.edges with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (measure_kernel 0 (measurable_pi_apply _) (measurable_pi_apply _)).mul ih

theorem links_bound {k : ℕ} (s : Term k) (x : Col k) :
    ‖linkWeight s x‖ ≤ 1 := by
  unfold linkWeight
  induction s.edges with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    apply mul_le_one₀ _ (norm_nonneg _) ih
    by_cases h : x e.1 < x e.2 <;> simp [kernel,h]

private theorem scalar_product_meas {k : ℕ} (n : ℕ) (y : Col k) :
    Measurable (fun x => prodKernel n x y) :=
  Finset.measurable_prod _ (fun i _ => measure_kernel _ (measurable_pi_apply i) measurable_const)

private theorem integrable_term {k : ℕ} (n : ℕ) (s : Term k) {y : Col k} (hy : y ∈ cube _) :
    IntegrableOn (fun x => linkWeight s x * prodKernel n x y) (cube (Fin k)) := by
  apply (integrableOn_const (C:=(1:ℝ)) (hs:=isCompact_Icc.measure_lt_top.ne)).mono'
    ((links_meas s).mul (scalar_product_meas n y)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (cube (Fin k)) from measurableSet_Icc)] with x hx
  change ‖linkWeight s x * prodKernel n x y‖ ≤ 1
  rw [norm_mul]
  exact mul_le_one₀ (links_bound s x) (norm_nonneg _) (prod_bound hx hy)

private theorem outer_integrable {k : ℕ} (n : ℕ) (s t : Term k) :
    IntegrableOn (fun y => linkWeight t y * ∫ x in cube (Fin k), linkWeight s x * prodKernel n x y)
      (cube (Fin k)) := by
  let D := cube (Fin k)
  have md : MeasurableSet D := measurableSet_Icc
  have vd : volume D = 1 := cube_volume _
  let _ : IsFiniteMeasure (volume.restrict D) := ⟨by rw [Measure.restrict_apply_univ,vd]; decide⟩
  have hm : Measurable (fun z : Col k × Col k => linkWeight s z.2 * prodKernel n z.2 z.1) := by
    apply ((links_meas s).comp measurable_snd).mul
    exact Finset.measurable_prod _ (fun i _ => measure_kernel n
      ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply i).comp measurable_fst))
  have sm := hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict D)
  apply (integrable_const (1:ℝ)).mono' (((links_meas t).stronglyMeasurable.mul sm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) md] with y hy
  change ‖linkWeight t y * ∫ x in D, linkWeight s x * prodKernel n x y‖ ≤ 1
  rw [norm_mul]
  apply mul_le_one₀ (links_bound t y) (norm_nonneg _)
  have h : ∀ᵐ x ∂volume.restrict D, ‖linkWeight s x * prodKernel n x y‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) md] with x hx
    rw [norm_mul]
    exact mul_le_one₀ (links_bound s x) (norm_nonneg _) (prod_bound hx hy)
  have := norm_setIntegral_le_of_norm_le_const_ae (by rw [vd]; decide : volume D < ⊤) h
  simpa [Measure.real,vd,D] using this

/-- One summand of the exact expansion, with the integer multiplicity kept outside. -/
noncomputable def termIntegral {k : ℕ} (n : ℕ) (s t : Term k) : ℝ :=
  ∫ y in cube (Fin k), linkWeight t y * ∫ x in cube (Fin k), linkWeight s x * prodKernel n x y

/-- Distribute an arbitrary finite endpoint comparison expansion through both integrals. -/
theorem expand_terms {k m : ℕ} (n : ℕ) (terms : Fin m → Term k) (sign : Col k → ℝ)
    (hsign : ∀ x, sign x = ∑ i, (terms i).coeff * linkWeight (terms i) x) :
    (∑ t : Fin m, ∑ s : Fin m, ((terms t).coeff:ℝ) * (terms s).coeff *
      termIntegral n (terms s) (terms t)) =
    (∫ y in cube (Fin k), sign y * ∫ x in cube (Fin k), sign x * prodKernel n x y) := by
  classical
  let D := cube (Fin k)
  let C (i : Fin m) : ℝ := (terms i).coeff
  let I (s : Fin m) (y : Col k) := ∫ x in D, linkWeight (terms s) x * prodKernel n x y
  let J (t s : Fin m) (y : Col k) := linkWeight (terms t) y * I s y
  have hi {y : Col k} (hy : y ∈ D) :
      (∫ x in D, sign x * prodKernel n x y) = ∑ s, C s * I s y := by
    calc
      _ = ∫ x in D, ∑ s, C s * (linkWeight (terms s) x * prodKernel n x y) := by
        apply setIntegral_congr_fun (show MeasurableSet D from measurableSet_Icc)
        intro x _
        simp only [hsign, Finset.sum_mul, mul_assoc,C]
      _ = _ := by
        rw [integral_finsetSum _ (fun s _ => (integrable_term n (terms s) hy).const_mul (C s))]
        simp only [integral_const_mul,I,D]
  have hj (t s : Fin m) : IntegrableOn (fun y => (C t * C s) * J t s y) D :=
    (outer_integrable n (terms s) (terms t)).const_mul (C t * C s)
  symm
  calc
    _ = ∫ y in D, ∑ t, ∑ s, (C t*C s)*J t s y := by
      apply setIntegral_congr_fun (show MeasurableSet D from measurableSet_Icc)
      intro y hy
      change sign y * (∫ x in D, sign x * prodKernel n x y) = _
      rw [hi hy,hsign]
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [C,J]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun s _ => hj t s))]
      simp_rw [integral_finsetSum _ (fun s _ => hj _ s),integral_const_mul]
      rfl

/-- Both endpoint matchings have been expanded into a finite sum of
integrals of directed comparisons with integer coefficients. -/
theorem five_row_expansion (n : ℕ) :
    (∑ t : Fin 26, ∑ s : Fin 26, ((terms t).coeff:ℝ) * (terms s).coeff *
      termIntegral n (terms s) (terms t)) =
      120 * ((OMA.S_oeis_a181199.a (n+2) : ℝ) / (5*(n+2)).factorial) :=
  (expand_terms n terms match5 match5_as_sum).trans (five_row_cube n)

#print axioms five_row_expansion
#print axioms match5_as_sum
end A181199.MatchingExpansion
