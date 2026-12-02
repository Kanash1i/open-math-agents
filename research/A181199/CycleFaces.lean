import OrderVolume
import WeightedPath

/-!
# Opening homogeneous kernel graphs on a cube face

Partition the cube by its largest coordinate. Ties are a null set.
Radial scaling of one such sector gives a face integral divided by the
sum of the number of variables and the degree of the integrand.
-/
namespace A181199.CycleFaces

open MeasureTheory Set A181199.OrderVolume A181199.Volterra
open scoped BigOperators Pointwise

variable {n : ℕ}
noncomputable section

private def sector (v : Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
  cube _ ∩ {z | ∀ j, z j ≤ z v}

private theorem measurable_sector (v : Fin (n+1)) : MeasurableSet (sector v) := by
  refine measurableSet_Icc.inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply v)

private theorem sum_sectors (f : (Fin (n+1) → ℝ) → ℝ) (h : IntegrableOn f (cube _)) :
    (∫ z in cube _, f z) = ∑ v : Fin (n+1), ∫ z in sector v, f z := by
  classical
  rw [← integral_indicator (show MeasurableSet (cube (Fin (n+1))) from measurableSet_Icc)]
  simp_rw [← integral_indicator (measurable_sector _)]
  rw [← integral_finsetSum _ (fun v _ => (h.mono_set (show sector v ⊆ cube _ from inter_subset_left)).integrable_indicator (measurable_sector v))]
  apply integral_congr_ae
  filter_upwards [ae_injective (Fin (n+1))] with x hx
  by_cases hc : x ∈ cube _
  · obtain ⟨v, _, hv⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
    have win : x ∈ sector v := ⟨hc, fun i => hv i (Finset.mem_univ _)⟩
    rw [Finset.sum_eq_single v, Set.indicator_of_mem win, Set.indicator_of_mem hc]
    · intro j _ hj
      exact Set.indicator_of_notMem (fun hz => hj (hx ((win.2 j).antisymm (hz.2 v)))) _
    · simp
  · rw [Set.indicator_of_notMem hc]
    exact (Finset.sum_eq_zero (fun j _ => Set.indicator_of_notMem (fun hz => hc hz.1) _)).symm

private def smallCube (n : ℕ) (t : ℝ) := Icc (0 : Fin n → ℝ) (fun _ => t)

private theorem sector_insert (v : Fin (n+1)) (t : ℝ) (u : Fin n → ℝ) :
    v.insertNth (α := fun _ => ℝ) t u ∈ sector v ↔ t ∈ Icc 0 1 ∧ u ∈ smallCube n t := by
  change ((∀ j, 0 ≤ v.insertNth (α := fun _ => ℝ) t u j) ∧
    (∀ j, v.insertNth (α := fun _ => ℝ) t u j ≤ 1)) ∧
    (∀ j, v.insertNth (α := fun _ => ℝ) t u j ≤ v.insertNth (α := fun _ => ℝ) t u v) ↔
      (0 ≤ t ∧ t ≤ 1) ∧ (∀ j, 0 ≤ u j) ∧ (∀ j, u j ≤ t)
  simp only [v.forall_iff_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, le_rfl,
    true_and]
  constructor
  · rintro ⟨⟨⟨ht, hu⟩, ⟨ht', _⟩⟩, hu'⟩
    exact ⟨⟨ht,ht'⟩,hu,hu'⟩
  · rintro ⟨⟨ht,ht'⟩,hu,hu'⟩
    exact ⟨⟨⟨ht,hu⟩,ht',fun i => (hu' i).trans ht'⟩,hu'⟩

private theorem sector_slice (f : (Fin (n+1) → ℝ) → ℝ) (h : IntegrableOn f (cube _)) (v : Fin (n+1)) :
    (∫ z in sector v, f z) = ∫ t in Icc (0:ℝ) 1, ∫ u in smallCube n t, f (v.insertNth t u) := by
  classical
  let g := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) v).symm
  let w := (sector v).indicator f
  have hi : Integrable w := (h.mono_set inter_subset_left).integrable_indicator (measurable_sector v)
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) v).symm
  have hg : Integrable (fun u => w (g u)) (volume.prod volume) :=
    (hp.integrable_comp_emb g.measurableEmbedding).mpr hi
  rw [← integral_indicator (measurable_sector v), ←hp.integral_comp' w]
  change (∫ z, w (g z) ∂(volume.prod volume)) = _
  rw [integral_prod _ hg, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem ht, ← integral_indicator (show MeasurableSet (smallCube n t) from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with u
    change (sector v).indicator f (v.insertNth t u) = _
    by_cases hu : u ∈ smallCube n t
    · simp [Set.indicator, (sector_insert _ _ _).mpr ⟨ht,hu⟩, hu]
    · have hn : v.insertNth (α := fun _ => ℝ) t u ∉ sector v := fun he => hu ((sector_insert _ _ _).mp he).2
      simp [Set.indicator, hn, hu]
  · rw [Set.indicator_of_notMem ht]
    have hz (u : Fin n → ℝ) : w (g (t,u)) = 0 := by
      exact Set.indicator_of_notMem (fun h => ht ((sector_insert v t u).mp h).1) _
    simp only [hz, integral_zero]

private theorem smul_cube (t : ℝ) (ht : 0 < t) :
    t • cube (Fin n) = smallCube n t := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  change ((∀ i, 0 ≤ t⁻¹ * z i) ∧ (∀ i, t⁻¹ * z i ≤ 1)) ↔ (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ t)
  simp only [← div_eq_inv_mul, le_div_iff₀ ht, div_le_iff₀ ht, zero_mul, one_mul]

private theorem face_scale (f : (Fin (n+1) → ℝ) → ℝ) (d : ℕ)
    (hom : ∀ t : ℝ, 0 < t → ∀ z, f (t • z) = t^d * f z) (v : Fin (n+1)) (t : ℝ) (ht : 0 < t) :
    (∫ u in smallCube n t, f (v.insertNth t u)) =
      t^(n+d) * ∫ u in cube (Fin n), f (v.insertNth 1 u) := by
  have scale := Measure.setIntegral_comp_smul_of_pos volume (fun u : Fin n → ℝ => f (v.insertNth t u))
    (cube (Fin n)) ht
  have commute (z : Fin n → ℝ) :
      v.insertNth (α := fun _ => ℝ) t (t • z) = t • v.insertNth (α := fun _ => ℝ) 1 z := by
    funext i
    cases i using v.succAboveCases <;> simp
  simp only [commute, hom t ht, integral_const_mul, smul_cube t ht, smul_eq_mul,
    Module.finrank_pi, Fintype.card_fin] at scale
  rw [pow_add]
  have ht' : t^n ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp at scale
  linear_combination -scale

private theorem sector_face (f : (Fin (n+1) → ℝ) → ℝ) (d : ℕ)
    (h : IntegrableOn f (cube _))
    (hom : ∀ t : ℝ, 0 < t → ∀ z, f (t • z) = t^d * f z) (v : Fin (n+1)) :
    (∫ z in sector v, f z) =
      (∫ u in cube (Fin n), f (v.insertNth 1 u)) / ((n+d+1 : ℕ) : ℝ) := by
  rw [sector_slice _ h, setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := 1)).symm]
  have sc := setIntegral_congr_fun (μ := (volume : Measure ℝ)) measurableSet_Ioc
    (s := Ioc (0:ℝ) 1)
    (f := fun t => ∫ u in smallCube n t, f (v.insertNth t u))
    (g := fun t => t^(n+d) * ∫ u in cube (Fin n), f (v.insertNth 1 u))
    (fun t ht => face_scale f d hom v t ht.1)
  rw [sc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_mul_const, integral_pow]
  simp
  ring

/-- A homogeneous integrand over a unit cube is determined by its top faces.
The factor is the number of variables plus the total homogeneity degree. -/
theorem homogeneous_faces (f : (Fin (n+1) → ℝ) → ℝ) (d : ℕ)
    (h : IntegrableOn f (cube _))
    (hom : ∀ t : ℝ, 0 < t → ∀ z, f (t • z) = t^d * f z) :
    ((n+d+1 : ℕ) : ℝ) * (∫ z in cube _, f z) =
      ∑ v : Fin (n+1), ∫ u in cube (Fin n), f (v.insertNth 1 u) := by
  rw [sum_sectors f h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [sector_face f d h hom v]
  have hd : ((n+d+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Volterra kernel product on a finite directed graph. Parallel edges and
isolated vertices are allowed. -/
def graphWeight {k : ℕ} (tail head : Fin k → Fin (n+1)) (p : Fin k → ℕ)
    (z : Fin (n+1) → ℝ) : ℝ :=
  ∏ e, kernel (p e) (z (tail e)) (z (head e))

private theorem graph_homogeneous {k : ℕ} (tail head : Fin k → Fin (n+1)) (p : Fin k → ℕ)
    (t : ℝ) (ht : 0 < t) (z : Fin (n+1) → ℝ) :
    graphWeight tail head p (t • z) = t^(∑ e, p e) * graphWeight tail head p z := by
  have scale (a b : ℝ) (u : ℕ) : kernel u (t*a) (t*b) = t^u * kernel u a b := by
    by_cases h : a < b
    · rw [kernel, if_pos (mul_lt_mul_of_pos_left h ht), kernel, if_pos h, ← mul_sub, mul_pow]
      ring
    · simp [kernel, h, not_lt.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt h) ht.le)]
  simp only [graphWeight, Pi.smul_apply, smul_eq_mul, scale, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

private theorem graph_integrable {k : ℕ} (tail head : Fin k → Fin (n+1)) (p : Fin k → ℕ) :
    IntegrableOn (graphWeight tail head p) (cube _) := by
  have me (i j : Fin (n+1)) (d : ℕ) :
      Measurable (fun z : Fin (n+1) → ℝ => kernel d (z i) (z j)) := by
    unfold kernel
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
      (by fun_prop) measurable_const
  have hm : Measurable (graphWeight tail head p) :=
    Finset.measurable_prod _ (fun e _ => me _ _ _)
  have c : IntegrableOn (fun _ : Fin (n+1) → ℝ => (1:ℝ)) (cube _) :=
    integrableOn_const (by rw [cube_volume (Fin (n+1))]; exact ENNReal.one_ne_top)
  apply c.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet (cube (Fin (n+1))) from measurableSet_Icc)] with z hz
  have h (j : Fin (n+1)) : z j ∈ Icc (0:ℝ) 1 := ⟨hz.1 j, hz.2 j⟩
  have hk (e : Fin k) := A181199.Paths.kernel_in_unit (p e) (h (tail e)) (h (head e))
  rw [Real.norm_eq_abs, graphWeight, abs_of_nonneg (Finset.prod_nonneg (fun e _ => (hk e).1))]
  exact Finset.prod_le_one (fun e _ => (hk e).1) (fun e _ => (hk e).2)

open Classical in
/-- Open a homogeneous kernel graph at its sinks. A vertex that carries an
outgoing edge contributes zero on its top face, since the other endpoint is
at most one. For a directed alternating cycle each surviving face is the
cycle cut at a sink with both new endpoints pinned at one. -/
theorem graph_sink_faces {k : ℕ} (tail head : Fin k → Fin (n+1)) (p : Fin k → ℕ) :
    (((n + (∑ e, p e) + 1 : ℕ) : ℝ)) * (∫ z in cube _, graphWeight tail head p z) =
      ∑ v ∈ Finset.univ.filter (fun v => ∀ e, tail e ≠ v),
        ∫ u in cube (Fin n), graphWeight tail head p (v.insertNth 1 u) := by
  classical
  rw [homogeneous_faces _ _ (graph_integrable tail head p) (graph_homogeneous tail head p)]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro v _ hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hv
  obtain ⟨e,he⟩ := hv
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  unfold graphWeight
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  have top (i : Fin (n+1)) : v.insertNth (α := fun _ => ℝ) 1 u i ≤ 1 := by
    cases i using v.succAboveCases with
    | x => simp
    | p j => simpa only [Fin.insertNth_apply_succAbove] using (show u j ≤ (1:ℝ) from hu.2 j)
  simp [he, kernel, not_lt.mpr (top (head e))]

/-- An alternating cycle with `k` sources followed by `k` sinks in the vertex order.
Each source sends one edge to the sink of the same index and one to the next. -/
def cycleTail (k : ℕ) : Fin (k+k) → Fin (k+k) :=
  Fin.addCases (Fin.castAdd k) (Fin.castAdd k)

def cycleHead (k : ℕ) : Fin (k+k) → Fin (k+k) :=
  Fin.addCases (Fin.natAdd k) (fun i => Fin.natAdd k (finRotate k i))

/-- Opening an alternating cycle yields exactly one pinned integral per sink. -/
theorem alternating_cycle_faces (l : ℕ) (p : Fin ((l+1)+(l+1)) → ℕ) :
    ((((l+1)+(l+1)+(∑ e, p e) : ℕ) : ℝ)) *
        (∫ z in cube _, graphWeight (cycleTail (l+1)) (cycleHead (l+1)) p z) =
      ∑ j : Fin (l+1), ∫ u in cube (Fin ((l+1)+l)),
        graphWeight (cycleTail (l+1)) (cycleHead (l+1)) p ((Fin.natAdd (l+1) j).insertNth 1 u) := by
  classical
  let k := l+1
  have hterm (j : Fin k) : ¬∀ e, cycleTail k e ≠ Fin.castAdd k j := by
    intro h
    exact h (Fin.castAdd k j) (by simp [cycleTail])
  have dis (i j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd k j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = k + j.val at h
    have := i.isLt
    omega
  have hsink (j : Fin k) : ∀ e, cycleTail k e ≠ Fin.natAdd k j :=
    Fin.addCases (fun i => by simpa only [cycleTail, Fin.addCases_left] using dis i j)
      (fun i => by simpa only [cycleTail, Fin.addCases_right] using dis i j)
  have sum_sinks (F : Fin (k+k) → ℝ) :
      (∑ v ∈ Finset.univ.filter (fun v => ∀ e, cycleTail k e ≠ v), F v) =
      ∑ j : Fin k, F (Fin.natAdd k j) := by
    rw [Finset.sum_filter, Fin.sum_univ_add (a := k) (b := k)]
    simp only [hterm, if_false, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl (fun i _ => if_pos (hsink i))
  have key := graph_sink_faces (n := k+l) (cycleTail k) (cycleHead k) p
  have full := key.trans (sum_sinks (fun v => ∫ u in cube (Fin (k+l)),
    graphWeight (cycleTail k) (cycleHead k) p (v.insertNth 1 u)))
  refine Eq.trans ?_ full
  congr 2
  dsimp [k]
  omega

end
end A181199.CycleFaces
