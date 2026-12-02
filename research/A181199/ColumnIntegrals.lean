import Andreief

namespace A181199.ColumnIntegrals

open A181199.Interlacing A181199.Volterra A181199.OrderVolume A181199.Andreief
open MeasureTheory Set
open scoped BigOperators

/-- Reindex column vectors as entries of the original rectangular filling. -/
def flatten {m n : ℕ} : (Fin n → Fin m → ℝ) ≃ᵐ (Fin m × Fin n → ℝ) where
  toFun z i := z i.2 i.1
  invFun x j i := x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_lambda _ (fun i => (measurable_pi_apply i.1).comp (measurable_pi_apply i.2))
  measurable_invFun := measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun i => measurable_pi_apply (i,j)))

theorem flatten_preserves_volume (m n : ℕ) :
    MeasurePreserving (flatten (m := m) (n := n)) := by
  refine ⟨flatten.measurable, ?_⟩
  rw [volume_pi (α := fun _ : Fin m × Fin n => ℝ)]
  refine (Measure.pi_eq fun s _ => ?_).symm
  have boxes : flatten ⁻¹' (univ.pi s) =
      univ.pi (fun j => univ.pi (fun i => s (i,j))) := by
    ext z
    simp [Set.mem_pi, flatten, Prod.forall]
    tauto
  rw [flatten.map_apply, boxes, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_prod_type_right]

/-- The consecutive-column step determinant with its entries in the reals. -/
theorem cast_step_det {m : ℕ} (x y : Fin m → ℝ) :
    ((stepMatrix x y).det : ℝ) = (kernelMatrix 0 x y).det := by
  rw [Int.cast_det]
  apply congrArg Matrix.det
  ext i j
  simp [kernelMatrix, stepMatrix, kernel]

/-- Product of adjacent-column determinants, before integrating the intermediate columns. -/
noncomputable def pathProduct {m n : ℕ} (z : Fin (n+1) → Fin m → ℝ) : ℝ :=
  ∏ j : Fin n, (kernelMatrix 0 (z j.castSucc) (z j.succ)).det

/-- Unit-interval measure restricted to increasing columns. -/
noncomputable def columnMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  volume.restrict (chamber (Equiv.refl (Fin m)))

/-- Exact regrouping of the original rectangle integral as one product of
identical ordered-column measures. -/
theorem by_columns (m n : ℕ) :
    (∫ z : Fin (n+1) → Fin m → ℝ, pathProduct z ∂Measure.pi (fun _ => columnMeasure m)) =
    ∫ x in cube (Fin m × Fin (n+1)), (weight x : ℝ) := by
  classical
  let C := chamber (Equiv.refl (Fin m))
  let S := univ.pi (fun _ : Fin (n+1) => C)
  let U := flatten ⁻¹' cube (Fin m × Fin (n+1))
  have ch (z : Fin m → ℝ) : z ∈ C ↔ z ∈ cube _ ∧ StrictMono z := Iff.rfl
  have memS (z : Fin (n+1) → Fin m → ℝ) :
      z ∈ S ↔ z ∈ U ∧ ∀ j, StrictMono (z j) := by
    change (∀ j ∈ univ, z j ∈ C) ↔ _
    simp only [Set.mem_univ, true_implies, ch]
    change (∀ j, ((∀ i, 0 ≤ z j i) ∧ ∀ i, z j i ≤ 1) ∧ StrictMono (z j)) ↔
      ((∀ i : Fin m × Fin (n+1), 0 ≤ z i.2 i.1) ∧
        (∀ i : Fin m × Fin (n+1), z i.2 i.1 ≤ 1)) ∧ _
    constructor
    · intro h
      exact ⟨⟨fun i => (h i.2).1.1 i.1, fun i => (h i.2).1.2 i.1⟩, fun j => (h j).2⟩
    · rintro ⟨⟨lo, hi⟩, strict⟩ j
      exact ⟨⟨fun i => lo (i,j), fun i => hi (i,j)⟩, strict j⟩
  have measurableS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurable_chamber _
  have measurableU : MeasurableSet U := flatten.measurable (by exact measurableSet_Icc)
  have eq (z : Fin (n+1) → Fin m → ℝ) :
      S.indicator pathProduct z = U.indicator (fun z => (weight (flatten z) : ℝ)) z := by
    by_cases hU : z ∈ U
    · rw [Set.indicator_of_mem hU]
      by_cases hcol : ∀ j, StrictMono (z j)
      · have hc : ∀ j, StrictMono (fun i => flatten z (i,j)) := hcol
        rw [Set.indicator_of_mem ((memS z).mpr ⟨hU,hcol⟩), weight, if_pos hc,
          Int.cast_prod]
        simp only [pathProduct, cast_step_det]; rfl
      · have hs : z ∉ S := fun hs => hcol ((memS z).mp hs).2
        have hc : ¬∀ j, StrictMono (fun i => flatten z (i,j)) := hcol
        rw [Set.indicator_of_notMem hs, weight, if_neg hc, Int.cast_zero]
    · have hs : z ∉ S := fun hs => hU ((memS z).mp hs).1
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hU]
  have hp := (flatten_preserves_volume m (n+1)).setIntegral_preimage_emb
    flatten.measurableEmbedding (fun x => (weight x : ℝ)) (cube (Fin m × Fin (n+1)))
  rw [← hp]
  change (∫ z, pathProduct z ∂Measure.pi (fun _ => volume.restrict C)) =
    ∫ z in U, (weight (flatten z) : ℝ)
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  change (∫ z in S, pathProduct z) = _
  rw [← integral_indicator measurableS, ← integral_indicator measurableU]
  exact integral_congr_ae (Filter.Eventually.of_forall eq)

end A181199.ColumnIntegrals
