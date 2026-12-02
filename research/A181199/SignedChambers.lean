import Andreief
import EndpointSigns

namespace A181199.SignedChambers
open MeasureTheory Set A181199.OrderVolume A181199.Andreief

private noncomputable def sgn (a b : ℝ) : ℝ := if a < b then 1 else if b < a then -1 else 0

/-- Sign of the ordering permutation, extended by zero on tied coordinates. -/
noncomputable def orientation {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∏ j, ∏ i ∈ Finset.Iio j, sgn (x i) (x j)

theorem orientation_perm {k : ℕ} (x : Fin k → ℝ) (s : Equiv.Perm (Fin k)) :
    orientation (x ∘ s) = (s.sign : ℤ) * orientation x := by
  apply s.prod_Iio_comp_eq_sign_mul_prod (f:=fun i j => sgn (x i) (x j))
  intro i j
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · simp [sgn,h,h.asymm]
  · simp [sgn,h]
  · simp [sgn,h,h.asymm]

theorem orientation_sorted {k : ℕ} {x : Fin k → ℝ} (h : StrictMono x) :
    orientation x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  apply Finset.prod_eq_one
  intro i hi
  simp [sgn,h (Finset.mem_Iio.mp hi)]

/-- Antisymmetrization recovers the integral of an alternating function on
one chamber. The coordinate-tie set has zero measure. -/
theorem alternating_integral {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (hf : IntegrableOn (fun x => orientation x * f x) (cube (Fin k)))
    (halt : ∀ x s, f (x ∘ ⇑(s : Equiv.Perm (Fin k))) = (s.sign : ℤ)*f x) :
    (∫ x in cube (Fin k), orientation x * f x) =
      (k.factorial:ℝ) * ∫ x in chamber (Equiv.refl (Fin k)), f x := by
  rw [cube_integral_symmetric _ hf]
  · congr 1
    apply setIntegral_congr_fun (measurable_chamber _)
    intro x hx
    change orientation x * f x = f x
    rw [orientation_sorted (show StrictMono x from fun _ _ hij => hx.2 _ _ hij),one_mul]
  · intro x s
    rw [orientation_perm,halt]
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h|h <;> simp [h]

theorem orientation_in_chamber {k : ℕ} {x : Fin k → ℝ} {s : Equiv.Perm (Fin k)}
    (hx : x ∈ chamber s) : orientation x = (s.sign : ℤ) := by
  have h : StrictMono (x ∘ ⇑s.symm) := by
    intro a b hab
    exact hx.2 _ _ (by simpa using hab)
  have e := orientation_perm (x ∘ ⇑s.symm) s
  rw [orientation_sorted h,mul_one] at e
  simpa [Function.comp_def] using e

/-- The fifteen explicit matching terms give the orientation on almost every
point of the five-dimensional integration cube. -/
theorem five_matchings_ae :
    ∀ᵐ x : Fin 5 → ℝ ∂volume.restrict (cube (Fin 5)),
      ((EndpointSigns.five (x 0) (x 1) (x 2) (x 3) (x 4):ℤ):ℝ) = orientation x := by
  rw [ae_restrict_iff' (show MeasurableSet (cube (Fin 5)) from measurableSet_Icc)]
  filter_upwards [ae_injective (Fin 5)] with x hi hc
  obtain ⟨s,hs⟩ := exists_chamber (Equiv.refl (Fin 5)) hi hc
  rw [EndpointSigns.five_in_chamber hs,orientation_in_chamber hs]

theorem measurable_orientation (k : ℕ) : Measurable (@orientation k) := by
  have one (i j : Fin k) : Measurable (fun x : Fin k → ℝ => sgn (x i) (x j)) :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)) measurable_const
      (Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const measurable_const)
  unfold orientation
  fun_prop

theorem orientation_bound {k : ℕ} :
    ∀ᵐ x ∂volume.restrict (cube (Fin k)), ‖orientation x‖ ≤ 1 := by
  rw [ae_restrict_iff' (show MeasurableSet (cube (Fin k)) from measurableSet_Icc)]
  filter_upwards [ae_injective (Fin k)] with x hi hc
  obtain ⟨s,hs⟩ := exists_chamber (Equiv.refl (Fin k)) hi hc
  rw [orientation_in_chamber hs]
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h|h <;> simp [h]

/-- The cube integral is invariant under permutation of its coordinate axes. -/
theorem permute_cube {k : ℕ} (f : (Fin k → ℝ) → ℝ) (s : Equiv.Perm (Fin k)) :
    (∫ x in cube (Fin k), f (x ∘ ⇑s.symm)) = ∫ x in cube (Fin k), f x := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) s
  have ev (x : Fin k → ℝ) (i : Fin k) : g x i = x (s.symm i) := by
    obtain ⟨j,rfl⟩ := s.surjective i
    simpa [g] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) s x j
  have stable : g ⁻¹' cube (Fin k) = cube (Fin k) := by
    ext x
    change ((∀ i,0 ≤ g x i) ∧ ∀ i,g x i ≤ 1) ↔ ((∀ i,0 ≤ x i) ∧ ∀ i,x i ≤ 1)
    simp_rw [ev]
    constructor
    · rintro ⟨lo,hi⟩
      exact ⟨fun i => by simpa using lo (s i),fun i => by simpa using hi (s i)⟩
    · rintro ⟨lo,hi⟩
      exact ⟨fun i => lo _,fun i => hi _⟩
  have e := (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) s).setIntegral_preimage_emb
    g.measurableEmbedding f (cube (Fin k))
  change (∫ x in g ⁻¹' cube (Fin k), f (g x)) = _ at e
  rw [stable] at e
  exact (by simpa only [show ∀ x, g x = x ∘ ⇑s.symm from fun x => funext (ev x)] using e)

/-- Expanding an alternating determinant removes the ordering constraint on
one endpoint. The factorial from the Leibniz sum cancels the chamber factor. -/
theorem integrate_one_endpoint {k : ℕ} (F : Fin k → ℝ → ℝ)
    (hF : ∀ i, IntegrableOn (F i) (Icc (0:ℝ) 1)) :
    (∫ x in chamber (Equiv.refl (Fin k)), evalDet F x) =
    ∫ x in cube (Fin k), orientation x * ∏ i, F i (x i) := by
  classical
  let P := Equiv.Perm (Fin k)
  let A := fun x : Fin k → ℝ => orientation x * ∏ i, F i (x i)
  let term := fun (s : P) (x : Fin k → ℝ) =>
    ((s.sign : ℤ):ℝ) * (orientation x * ∏ i, F (s i) (x i))
  have hμ : volume.restrict (cube (Fin k)) =
      Measure.pi (fun _ : Fin k => volume.restrict (Icc (0:ℝ) 1)) := by
    rw [cube,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
    rfl
  have ht (s : P) : IntegrableOn (term s) (cube (Fin k)) := by
    have hprod : IntegrableOn (fun x : Fin k → ℝ => ∏ i, F (s i) (x i)) (cube (Fin k)) := by
      rw [IntegrableOn,hμ]
      exact Integrable.fintype_prod (fun i => hF (s i))
    exact (hprod.bdd_mul (measurable_orientation k).aestronglyMeasurable orientation_bound).const_mul _
  have unpack (x : Fin k → ℝ) : orientation x * evalDet F x = ∑ s, term s x := by
    simp only [Andreief.evalDet,Matrix.det_apply',Matrix.of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    dsimp [term]
    ring
  have sym (x : Fin k → ℝ) (s : P) :
      term s x = A (x ∘ ⇑s.symm) := by
    dsimp only [term,A]
    rw [orientation_perm]
    have hh := Equiv.prod_comp s (fun i => F i (x (s.symm i)))
    simp only [Equiv.symm_apply_apply] at hh
    simp only [Function.comp_apply,← hh,Equiv.Perm.sign_symm]
    ring
  have alt : ∀ x (s : P), evalDet F (x ∘ ⇑s) = (s.sign : ℤ)*evalDet F x :=
    fun x s => Matrix.det_permute' s (Matrix.of (fun i j => F i (x j)))
  have hi : IntegrableOn (fun x => orientation x * evalDet F x) (cube (Fin k)) := by
    simp_rw [unpack]
    exact integrable_finsetSum _ (fun s _ => ht s)
  have tot := alternating_integral _ hi alt
  simp_rw [unpack] at tot
  rw [integral_finsetSum _ (fun s _ => ht s)] at tot
  have eq (s : P) : (∫ x in cube _, term s x) = ∫ x in cube _, A x := by
    simp_rw [sym]
    exact permute_cube _ s
  simp only [eq,Finset.sum_const,Finset.card_univ,P,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at tot
  exact mul_left_cancel₀ (by positivity : (k.factorial:ℝ) ≠ 0) tot.symm

#print axioms integrate_one_endpoint
#print axioms alternating_integral
#print axioms five_matchings_ae
end A181199.SignedChambers
