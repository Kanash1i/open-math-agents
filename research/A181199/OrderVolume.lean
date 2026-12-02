import Interlacing

/-!
# The volume of a strict order region in the unit cube

The unit cube is partitioned modulo its coordinate-tie hyperplanes into
equiprobable rank orders. This formalizes the passage between a bijective
tableau count and its normalized order-polytope volume in the five-row proof.
-/

namespace A181199.OrderVolume

open MeasureTheory Set Function
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι] {n : ℕ}

def cube (ι : Type*) := Icc (0 : ι → ℝ) 1

def chamber (e : ι ≃ Fin n) : Set (ι → ℝ) :=
  cube ι ∩ {x | ∀ i j, e i < e j → x i < x j}

theorem cube_volume (ι : Type*) [Fintype ι] : volume (cube ι) = 1 := by
  simp [cube, Real.volume_Icc_pi]

theorem measurable_chamber (e : ι ≃ Fin n) : MeasurableSet (chamber e) := by
  refine measurableSet_Icc.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

omit [Fintype ι] in
theorem chamber_order {x : ι → ℝ} {e : ι ≃ Fin n} (hx : x ∈ chamber e)
    (i j : ι) : x i < x j ↔ e i < e j := by
  refine ⟨?_, hx.2 i j⟩
  intro hij
  rcases lt_trichotomy (e i) (e j) with h|h|h
  · exact h
  · exact (hij.ne (congrArg x (e.injective h))).elim
  · exact (hij.asymm (hx.2 j i h)).elim

omit [Fintype ι] in
theorem disjoint_chambers (e f : ι ≃ Fin n) (hne : e ≠ f) :
    Disjoint (chamber e) (chamber f) := by
  apply Set.disjoint_left.mpr
  intro x he hf
  apply hne
  have mono : StrictMono (fun a : Fin n => f (e.symm a)) := by
    intro i j hij
    apply (chamber_order hf _ _).mp
    apply (chamber_order he _ _).mpr
    simpa using hij
  have idf := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun idf (e i)).symm

omit [Fintype ι] in
theorem exists_chamber (ref : ι ≃ Fin n) {x : ι → ℝ}
    (hx : Injective x) (hc : x ∈ cube ι) : ∃ e : ι ≃ Fin n, x ∈ chamber e := by
  let y := x ∘ ref.symm
  let s := Tuple.sort y
  have sorted : StrictMono (y ∘ s) := (Tuple.monotone_sort y).strictMono_of_injective
    ((hx.comp ref.symm.injective).comp s.injective)
  refine ⟨ref.trans s.symm, hc, ?_⟩
  intro i j hij
  exact (by simpa [y, Function.comp_def] using sorted hij)

theorem ae_injective (ι : Type*) [Fintype ι] :
    ∀ᵐ x : ι → ℝ, Injective x := by
  classical
  change ∀ᵐ x : ι → ℝ, ∀ ⦃i j : ι⦄, x i = x j → i = j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun _ _ => h
  · let S : Submodule ℝ (ι → ℝ) := LinearMap.ker ((LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ))
    have mem (x : ι → ℝ) : x ∈ S ↔ x i = x j := by
      simp [S, sub_eq_zero]
    have proper : S ≠ ⊤ := by
      intro eq
      have hz : (fun k : ι => if k=i then (1:ℝ) else 0) ∈ S := eq ▸ Submodule.mem_top
      exact (Ne.symm h) (by simpa using (mem _).mp hz)
    have null := Measure.addHaar_submodule volume S proper
    have outside : ∀ᵐ x : ι → ℝ, x ∉ S := by
      rw [ae_iff]
      simpa using null
    filter_upwards [outside] with x hx using fun hij => (hx ((mem x).mpr hij)).elim

omit [Fintype ι] in
theorem chamber_preimage (e : ι ≃ Fin n) : chamber e =
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e) ⁻¹' chamber (Equiv.refl (Fin n)) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have map (x : ι → ℝ) (i : ι) : f x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x i
  change chamber e = f ⁻¹' chamber (Equiv.refl (Fin n))
  ext x
  change (x ∈ cube ι ∧ _) ↔ (f x ∈ cube (Fin n) ∧ _)
  have hc : x ∈ cube ι ↔ f x ∈ cube (Fin n) := by
    constructor
    · rintro ⟨lo, hi⟩
      exact ⟨fun j => by obtain ⟨i,rfl⟩ := e.surjective j; simpa [map] using lo i,
        fun j => by obtain ⟨i,rfl⟩ := e.surjective j; simpa [map] using hi i⟩
    · rintro ⟨lo, hi⟩
      exact ⟨fun i => by simpa [map] using lo (e i),
        fun i => by simpa [map] using hi (e i)⟩
  rw [hc]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i j hij => ?_⟩
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    simpa only [map] using h a b hij
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun i j hij => by simpa only [map] using h (e i) (e j) hij⟩

private theorem chamber_volume_same (e : ι ≃ Fin n) :
    volume (chamber e) = volume (chamber (Equiv.refl (Fin n))) := by
  rw [chamber_preimage]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).measure_preimage
    (measurable_chamber _).nullMeasurableSet

/-- Any collection of orders has measure its size times the common chamber volume. -/
private theorem volume_collection (s : Finset (ι ≃ Fin n)) :
    volume (⋃ e ∈ s, chamber e) = s.card * volume (chamber (Equiv.refl (Fin n))) := by
  classical
  rw [measure_biUnion_finset]
  · simp only [chamber_volume_same, Finset.sum_const, nsmul_eq_mul]
  · exact fun e _ f _ hef => disjoint_chambers e f hef
  · exact fun e _ => measurable_chamber e

open Classical in
theorem ae_chamber_partition (e : ι ≃ Fin n) :
    (⋃ f ∈ (Finset.univ : Finset (ι ≃ Fin n)), chamber f) =ᵐ[volume] cube ι := by
  filter_upwards [ae_injective ι] with x hx
  apply propext
  change x ∈ (⋃ f ∈ (Finset.univ : Finset (ι ≃ Fin n)), chamber f) ↔ x ∈ cube ι
  simp only [Finset.mem_univ, iUnion_true, Set.mem_iUnion]
  constructor
  · rintro ⟨f, hf⟩
    exact hf.1
  · exact exists_chamber e hx

/-- Each rank order occupies exactly one `n!`th of the unit cube. -/
theorem chamber_volume (e : ι ≃ Fin n) : volume (chamber e) = 1 / (n.factorial : ℝ≥0∞) := by
  classical
  have total := (volume_collection (Finset.univ : Finset (ι ≃ Fin n))).symm.trans
    ((measure_congr (ae_chamber_partition e)).trans (cube_volume ι))
  rw [chamber_volume_same]
  apply (ENNReal.eq_div_iff (by positivity) (by simp)).mpr
  simpa [Fintype.card_equiv e, Fintype.card_congr e] using total

/-- Volume of a union of any selected collection of rank orders. -/
theorem selected_orders_volume (s : Finset (ι ≃ Fin n)) :
    volume (⋃ e ∈ s, chamber e) = (s.card : ℝ≥0∞) / n.factorial := by
  rw [volume_collection, chamber_volume]
  simp [div_eq_mul_inv]

open A181199.Interlacing

open Classical in
/-- The unit-cube volume of the increasing fillings region at *any* height and
width, with precisely the inequalities in the Left to Solve problem. -/
theorem tableau_region_volume (m n : ℕ) :
    volume (cube (Fin m × Fin n) ∩ {x | FourDirections x}) =
      ((Finset.univ.filter (fun e : Fin m × Fin n ≃ Fin (m*n) => FourDirections e)).card : ℝ≥0∞)
        / (m*n).factorial := by
  classical
  let s := Finset.univ.filter (fun e : Fin m × Fin n ≃ Fin (m*n) => FourDirections e)
  have valid_iff {x : Fin m × Fin n → ℝ} {e : Fin m × Fin n ≃ Fin (m*n)}
      (he : x ∈ chamber e) : FourDirections x ↔ FourDirections e := by
    simp only [FourDirections, chamber_order he]
  suffices decomp : (cube (Fin m × Fin n) ∩ {x | FourDirections x} : Set (Fin m × Fin n → ℝ))
      =ᵐ[volume] ⋃ e ∈ s, chamber e by
    exact (measure_congr decomp).trans (selected_orders_volume s)
  filter_upwards [ae_injective (Fin m × Fin n)] with x hx
  apply propext
  change (x ∈ cube _ ∧ FourDirections x) ↔ x ∈ (⋃ e ∈ s, chamber e)
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hc, hv⟩
    obtain ⟨e, he⟩ := exists_chamber (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)) hx hc
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (valid_iff he).mp hv⟩, he⟩
  · rintro ⟨e, hes, he⟩
    exact ⟨he.1, (valid_iff he).mpr (Finset.mem_filter.mp hes).2⟩

/-- Direct normalization of the count `a` from the official A181199 statement. -/
theorem official_region_volume (n : ℕ) :
    volume (cube (Fin 5 × Fin n) ∩ {x | FourDirections x}) =
      (OMA.S_oeis_a181199.a n : ℝ≥0∞) / (5*n).factorial :=
  tableau_region_volume 5 n

private theorem measurable_directions (m n : ℕ) :
    MeasurableSet {x : Fin m × Fin n → ℝ | FourDirections x} := by
  have comp (a b : Fin m × Fin n) : MeasurableSet {x : Fin m × Fin n → ℝ | x a < x b} :=
    measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  simp only [FourDirections, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun l => ?_
  exact (MeasurableSet.iInter fun _ => comp (i,j) (k,l)).inter
    ((MeasurableSet.iInter fun _ => comp (i,j) (k,l)).inter
      ((MeasurableSet.iInter fun _ => comp (i,j) (k,l)).inter
       (MeasurableSet.iInter fun _ => comp (i,l) (k,j))))

open Classical in
/-- The initial determinant integral in the Volterra argument, for every
positive width and arbitrary height. `weight` is the product of adjacent
step-kernel determinants on increasing columns and zero elsewhere. -/
theorem integrated_weight (m n : ℕ) :
    (∫ x in cube (Fin m × Fin (n+1)), (weight x : ℝ)) =
      ((Finset.univ.filter (fun e : Fin m × Fin (n+1) ≃ Fin (m*(n+1)) =>
        FourDirections e)).card : ℝ) / (m*(n+1)).factorial := by
  classical
  let region := {x : Fin m × Fin (n+1) → ℝ | FourDirections x}
  calc
    _ = ∫ x in cube (Fin m × Fin (n+1)), region.indicator (fun _ => (1 : ℝ)) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_injective (Fin m × Fin (n+1)))] with x hx
      rw [weight_eq_indicator _ hx]
      by_cases valid : FourDirections x <;> simp [region, Set.indicator, valid]
    _ = (volume (cube (Fin m × Fin (n+1)) ∩ region)).toReal := by
      rw [setIntegral_indicator (measurable_directions _ _), setIntegral_const]
      simp [measureReal_def, region]
    _ = _ := by
      dsimp [region]
      rw [tableau_region_volume]
      simp

/-- Exact normalized determinant integral for the official five-row sequence. -/
theorem official_integrated_weight (n : ℕ) :
    (∫ x in cube (Fin 5 × Fin (n+1)), (weight x : ℝ)) =
      (OMA.S_oeis_a181199.a (n+1) : ℝ) / (5*(n+1)).factorial :=
  integrated_weight 5 n

end A181199.OrderVolume
