import Volterra
import Raising

/-! Pointwise and integrated endpoint identities for arbitrary alternating Volterra paths. -/
namespace A181199.Paths
open A181199.Volterra Finset MeasureTheory

theorem kernel_raise (p : ℕ) (x y : ℝ) :
    (p+1:ℝ) * kernel (p+1) x y = (y-x) * kernel p x y := by
  by_cases h : x < y
  · simp only [kernel,if_pos h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hp : (p:ℝ)+1 ≠ 0 := by positivity
    have hf : (p.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  · simp [kernel,h]

noncomputable def edge (i p : ℕ) (t : ℕ → ℝ) : ℝ :=
  if Even i then kernel p (t i) (t (i+1)) else kernel p (t (i+1)) (t i)

noncomputable def pathWeight (l : ℕ) (p : ℕ → ℕ) (t : ℕ → ℝ) : ℝ :=
  ∏ i ∈ range l, edge i (p i) t

noncomputable def raisedWeight (l : ℕ) (p : ℕ → ℕ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  edge i (p i+1) t * ∏ h ∈ (range l).erase i, edge h (p h) t

private theorem edge_raise (i p : ℕ) (t : ℕ → ℝ) :
    (p+1:ℝ) * ((-1:ℝ)^i * edge i (p+1) t) = (t (i+1)-t i) * edge i p t := by
  rcases Nat.even_or_odd i with he | ho
  · simpa [edge,he,he.neg_one_pow] using kernel_raise p (t i) (t (i+1))
  · have hn : ¬ Even i := by rcases ho with ⟨a,ha⟩; rintro ⟨b,hb⟩; omega
    simp only [edge,if_neg hn,ho.neg_one_pow,neg_one_mul,mul_neg]
    rw [kernel_raise]
    ring

/-- The endpoint weighted identity before integration. Vertices may coincide or lie in any order. -/
theorem pointwise_weighted (l : ℕ) (p : ℕ → ℕ) (t : ℕ → ℝ) :
    ∑ i ∈ range l, (p i+1:ℝ) * ((-1:ℝ)^i * raisedWeight l p t i) =
      (t l - t 0) * pathWeight l p t := by
  have sumdiff : ∑ i ∈ range l, (t (i+1)-t i) = t l-t 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,ih]; ring
  rw [←sumdiff, sum_mul]
  apply sum_congr rfl
  intro i hi
  unfold raisedWeight pathWeight
  rw [← mul_prod_erase _ _ hi]
  rw [←mul_assoc ((-1:ℝ)^i), ←mul_assoc,edge_raise,mul_assoc]

/-- Integrating the pointwise identity gives the weighted premise of pinned_raising.
The coordinate map can encode any number of free vertices or fixed boundary pins. -/
theorem integrated_weighted {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (l : ℕ) (p : ℕ → ℕ) (t : X → ℕ → ℝ) (b : ℝ)
    (hend : ∀ᵐ z ∂μ, t z l - t z 0 = b)
    (hi : ∀ i ∈ range l, Integrable (fun z => raisedWeight l p (t z) i) μ) :
    ∑ i ∈ range l, (p i+1:ℝ) * ((-1:ℝ)^i * ∫ z, raisedWeight l p (t z) i ∂μ) =
      b * ∫ z, pathWeight l p (t z) ∂μ := by
  calc
    _ = ∫ z, ∑ i ∈ range l, (p i+1:ℝ) * ((-1:ℝ)^i * raisedWeight l p (t z) i) ∂μ := by
      rw [integral_finsetSum (range l) (fun i h => ((hi i h).const_mul ((-1:ℝ)^i)).const_mul (p i+1:ℝ))]
      simp only [integral_const_mul]
    _ = ∫ z, b * pathWeight l p (t z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hend] with z hz
      rw [pointwise_weighted,hz]
    _ = _ := integral_const_mul _ _

theorem kernel_in_unit {x y : ℝ} (p : ℕ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    kernel p x y ∈ Set.Icc 0 1 := by
  by_cases h : x < y
  · rw [kernel,if_pos h]
    have hp : 0 < (p.factorial:ℝ) := by positivity
    have h1 : 1 ≤ (p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
    have hxy : y-x ≤ 1 := by linarith [hx.1,hy.2]
    exact ⟨div_nonneg (pow_nonneg (sub_nonneg.mpr h.le) _) hp.le,
      (div_le_one hp).mpr ((pow_le_one₀ (sub_nonneg.mpr h.le) hxy).trans h1)⟩
  · simp [kernel,h]

/-- Measurable vertices confined to the unit cube automatically supply all required integrability. -/
theorem raised_integrable_on_unit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (l : ℕ) (p : ℕ → ℕ) (t : X → ℕ → ℝ)
    (hmt : ∀ j, Measurable (fun z => t z j))
    (ht : ∀ᵐ z ∂μ, ∀ j, t z j ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    Integrable (fun z => raisedWeight l p (t z) i) μ := by
  have mk (s r : ℕ) (d : ℕ) : Measurable (fun z => kernel d (t z s) (t z r)) := by
    unfold kernel
    apply Measurable.ite (measurableSet_lt (hmt s) (hmt r))
    · fun_prop
    · exact measurable_const
  have me (j d : ℕ) : Measurable (fun z => edge j d (t z)) := by
    by_cases even : Even j
    · simpa [edge,even] using mk j (j+1) d
    · simpa [edge,even] using mk (j+1) j d
  have mr : Measurable (fun z => raisedWeight l p (t z) i) :=
    (me i (p i+1)).mul (Finset.measurable_prod _ (fun j _ => me j (p j)))
  apply (integrable_const (1:ℝ)).mono' mr.aestronglyMeasurable
  filter_upwards [ht] with z hz
  have he (j d : ℕ) : edge j d (t z) ∈ Set.Icc (0:ℝ) 1 := by
    by_cases even : Even j
    · simpa [edge,even] using kernel_in_unit d (hz j) (hz (j+1))
    · simpa [edge,even] using kernel_in_unit d (hz (j+1)) (hz j)
  have non := prod_nonneg (s := (range l).erase i) (fun j _ => (he j (p j)).1)
  have le := prod_le_one (s := (range l).erase i) (fun j _ => (he j (p j)).1) (fun j _ => (he j (p j)).2)
  rw [Real.norm_eq_abs,raisedWeight,abs_of_nonneg (mul_nonneg (he i _).1 non)]
  exact (mul_le_mul_of_nonneg_left le (he i _).1).trans (by simpa using (he i (p i+1)).2)

theorem unit_path_weighted {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (l : ℕ) (p : ℕ → ℕ) (t : X → ℕ → ℝ) (b : ℝ)
    (hmt : ∀ j, Measurable (fun z => t z j))
    (ht : ∀ᵐ z ∂μ, ∀ j, t z j ∈ Set.Icc (0:ℝ) 1)
    (hend : ∀ᵐ z ∂μ, t z l - t z 0 = b) :
    ∑ i ∈ range l, (p i+1:ℝ) * ((-1:ℝ)^i * ∫ z, raisedWeight l p (t z) i ∂μ) =
      b * ∫ z, pathWeight l p (t z) ∂μ :=
  integrated_weighted μ l p t b hend (fun i _ => raised_integrable_on_unit μ l p t hmt ht i)

#print axioms unit_path_weighted
#print axioms pointwise_weighted
#print axioms integrated_weighted
end A181199.Paths
