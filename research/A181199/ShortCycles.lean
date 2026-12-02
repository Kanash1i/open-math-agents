import CycleFaces
import SignedChambers
import IntegralRaising

/-! Opening a four-edge cycle as two actual even pinned path integrals. -/
namespace A181199.ShortCycles

open MeasureTheory Set A181199.OrderVolume A181199.Volterra A181199.Paths
open A181199.CycleFaces

theorem cubeMeasure_eq (r : ℕ) : cubeMeasure r = volume.restrict (cube (Fin r)) := by
  have h : unitMeasure = volume.restrict (Icc (0:ℝ) 1) :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := 1))
  unfold cubeMeasure
  simp_rw [h]
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  congr 1
  ext x
  change (∀ i ∈ (univ : Set (Fin r)), x i ∈ Icc 0 1) ↔ ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1)
  simp [forall_and]

theorem reflect_cube {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∫ u in cube (Fin n), f (1-u)) = ∫ u in cube (Fin n), f u := by
  let g := MeasurableEquiv.subLeft (1 : Fin n → ℝ)
  have h : g ⁻¹' cube (Fin n) = cube (Fin n) := by
    ext x
    change ((∀ i, 0 ≤ 1-x i) ∧ ∀ i, 1-x i ≤ 1) ↔ ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1)
    simp [and_comm]
  have eq := (volume.measurePreserving_sub_left (1 : Fin n → ℝ)).setIntegral_preimage_emb
    g.measurableEmbedding f (cube (Fin n))
  change (∫ x in g ⁻¹' cube (Fin n), f (1-x)) = _ at eq
  rwa [h] at eq

theorem reflect_kernel (d : ℕ) (a b : ℝ) : kernel d (1-a) (1-b) = kernel d b a := by
  simp only [kernel, sub_lt_sub_iff_left, sub_sub_sub_cancel_left]

/-- The four degrees in path traversal order. Only indices less than four are used. -/
def fourPowers (a b c d : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

private theorem path_four (a b c d : ℕ) :
    pathIntegral 3 (fourPowers a b c d) 0 =
    ∫ x in cube (Fin 3), kernel a 0 (x 0) * kernel b (x 1) (x 0) *
      kernel c (x 1) (x 2) * kernel d 0 (x 2) := by
  rw [pathIntegral, cubeMeasure_eq]
  apply integral_congr_ae
  filter_upwards with x
  norm_num [pathWeight, Finset.prod_range_succ, edge, vertex, fourPowers]
  rfl

private theorem cut_to_path (a b c d : ℕ) :
    (∫ x in cube (Fin 3), kernel a (x 0) 1 * kernel b (x 0) (x 2) *
      kernel c (x 1) (x 2) * kernel d (x 1) 1) =
      pathIntegral 3 (fourPowers a b c d) 0 := by
  rw [path_four, ← reflect_cube (fun x : Fin 3 → ℝ => kernel a (x 0) 1 *
    kernel b (x 0) (x 2) * kernel c (x 1) (x 2) * kernel d (x 1) 1)]
  have refl1 (i : ℕ) (t : ℝ) : kernel i (1-t) 1 = kernel i 0 t := by
    simpa only [sub_zero] using reflect_kernel i t 0
  simp only [Pi.sub_apply,Pi.one_apply,reflect_kernel,refl1]
  have eq := A181199.SignedChambers.permute_cube (fun x : Fin 3 → ℝ =>
    kernel a 0 (x 0) * kernel b (x 1) (x 0) * kernel c (x 1) (x 2) * kernel d 0 (x 2))
    (Equiv.swap (1 : Fin 3) 2)
  simpa [Equiv.swap_apply_def] using eq

/-- The two choices of sink give pinned four-edge paths, with pairwise rotated degrees.
Both endpoints of each path have coordinate zero. -/
theorem four_edge_cycle (p : Fin 4 → ℕ) :
    (((4 + ∑ e, p e : ℕ) : ℝ)) *
      (∫ z in cube (Fin 4), graphWeight (cycleTail 2) (cycleHead 2) p z) =
    pathIntegral 3 (fourPowers (p 0) (p 2) (p 1) (p 3)) 0 +
      pathIntegral 3 (fourPowers (p 2) (p 0) (p 3) (p 1)) 0 := by
  rw [alternating_cycle_faces 1 p, Fin.sum_univ_two, ← cut_to_path, ← cut_to_path]
  have ev (x : Fin 3 → ℝ) (i : Fin 2) :
      graphWeight (cycleTail 2) (cycleHead 2) p ((Fin.natAdd 2 i).insertNth 1 x) =
      if i=0 then kernel (p 0) (x 0) 1 * kernel (p 2) (x 0) (x 2) *
        kernel (p 1) (x 1) (x 2) * kernel (p 3) (x 1) 1
      else kernel (p 2) (x 0) 1 * kernel (p 0) (x 0) (x 2) *
        kernel (p 3) (x 1) (x 2) * kernel (p 1) (x 1) 1 := by
    unfold graphWeight
    rw [Fin.prod_univ_four]
    fin_cases i
    · simp only [show (⟨0, by decide⟩ : Fin 2) = 0 by decide, if_true]
      change kernel (p 0) (x 0) 1 * kernel (p 1) (x 1) (x 2) *
        kernel (p 2) (x 0) (x 2) * kernel (p 3) (x 1) 1 = _
      ring
    · simp only [show (⟨1, by decide⟩ : Fin 2) ≠ 0 by decide, if_false]
      change kernel (p 0) (x 0) (x 2) * kernel (p 1) (x 1) 1 *
        kernel (p 2) (x 0) 1 * kernel (p 3) (x 1) (x 2) = _
      ring
  simp only [ev, if_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]

end A181199.ShortCycles
