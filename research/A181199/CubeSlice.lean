import PathSplit

namespace A181199.Paths
open MeasureTheory Set

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitMeasure where
  measure_univ := by simp [unitMeasure]

noncomputable def cubeMeasure (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi (fun _ => unitMeasure)

instance (r : ℕ) : IsProbabilityMeasure (cubeMeasure r) := by
  unfold cubeMeasure
  infer_instance

theorem cube_in_unit (r : ℕ) :
    ∀ᵐ z ∂cubeMeasure r, ∀ i, z i ∈ Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  have h : ∀ᵐ a ∂unitMeasure, a ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (α := ℝ) (a := 0) (b := 1))] with a ha
    exact ⟨ha.1.le,ha.2⟩
  exact (measurePreserving_eval (μ := fun _ : Fin r => unitMeasure) i).quasiMeasurePreserving.ae h

set_option backward.isDefEq.respectTransparency false in
theorem cube_slice {r : ℕ} (i : Fin (r+1)) (f : (Fin (r+1) → ℝ) → ℝ)
    (hf : Integrable f (cubeMeasure (r+1))) :
    (∫ x, f x ∂cubeMeasure (r+1)) =
    ∫ y, ∫ z, f (i.insertNth z y) ∂unitMeasure ∂cubeMeasure r := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => ℝ) i).symm
  have mp : MeasurePreserving e (unitMeasure.prod (cubeMeasure r)) (cubeMeasure (r+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) => unitMeasure) i).symm
  rw [←mp.integral_comp' f]
  exact integral_prod_symm (fun z => f (e z)) ((mp.integrable_comp_emb e.measurableEmbedding).mpr hf)

/-- Coordinate zero and the far endpoint are pinned. Exactly r interior vertices are integrated. -/
def vertex {r : ℕ} (b : ℝ) (x : Fin r → ℝ) (i : ℕ) : ℝ :=
  if i=0 then 0 else if h : i-1 < r then x ⟨i-1,h⟩ else b

theorem vertex_measurable (r i : ℕ) (b : ℝ) : Measurable (fun x : Fin r → ℝ => vertex b x i) := by
  unfold vertex
  by_cases h : i = 0
  · simp [h]
  · by_cases h' : i-1 < r
    · simpa [h,h'] using (show Measurable (fun x : Fin r → ℝ => x ⟨i-1,h'⟩) from measurable_pi_apply _)
    · simp [h,h']

theorem vertex_in_unit (r : ℕ) {b : ℝ} (hb : b ∈ Icc 0 1) :
    ∀ᵐ x ∂cubeMeasure r, ∀ i, vertex b x i ∈ Icc 0 1 := by
  filter_upwards [cube_in_unit r] with x hx
  intro i
  unfold vertex
  split
  · simp
  · split
    · exact hx _
    · exact hb

theorem vertex_update {r : ℕ} (i : Fin r) (b z : ℝ) (x : Fin r → ℝ) :
    vertex b (Function.update x i z) = Function.update (vertex b x) (i.val+1) z := by
  ext j
  by_cases h : j = i.val+1
  · subst j; simp [vertex,i.isLt]
  · rw [Function.update_of_ne h]
    unfold vertex
    split
    · rfl
    · rename_i hj
      split
      · apply Function.update_of_ne
        intro eq
        have := congrArg Fin.val eq
        dsimp at this
        omega
      · rfl

theorem vertex_endpoints (r : ℕ) (b : ℝ) (x : Fin r → ℝ) :
    vertex b x (r+1) - vertex b x 0 = b := by simp [vertex]

#print axioms cube_slice
end A181199.Paths
