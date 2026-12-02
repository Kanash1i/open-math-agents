import OrderVolume
import Volterra

/-!
# Andréief's determinant integration identity

This is the independent-coordinate integral identity used to eliminate
intermediate columns in the Volterra-kernel proof of A181199.
-/
namespace A181199.Andreief

open MeasureTheory
open scoped BigOperators

/-- A determinant of column evaluations. -/
noncomputable def evalDet {r : ℕ} {X : Type*} (F : Fin r → X → ℝ) (x : Fin r → X) : ℝ :=
  (Matrix.of (fun i j => F i (x j))).det

/-- Andréief's identity for a sigma-finite base measure. Only pairwise
integrability is required. The cross-integral matrix is transposed at the
end, which leaves its determinant unchanged. -/
theorem integral_det_mul_det {r : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (F G : Fin r → X → ℝ)
    (h : ∀ i j, Integrable (fun u => F i u * G j u) μ) :
    Integrable (fun x : Fin r → X => evalDet F x * evalDet G x) (Measure.pi fun _ => μ) ∧
    (∫ x : Fin r → X, evalDet F x * evalDet G x ∂(Measure.pi fun _ => μ)) =
      (r.factorial : ℝ) * (Matrix.of (fun i j => ∫ u, F i u * G j u ∂μ)).det := by
  classical
  let P := Equiv.Perm (Fin r)
  let eps (s : P) : ℝ := (Equiv.Perm.sign s : ℤ)
  let term (s t : P) (x : Fin r → X) := (eps s * eps t) * ∏ i, (F (s i) (x i) * G (t i) (x i))
  let C : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i j => ∫ u, F j u * G i u ∂μ)
  have expanded (x : Fin r → X) : evalDet F x * evalDet G x = ∑ s : P, ∑ t : P, term s t x := by
    simp only [evalDet, Matrix.det_apply', Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    dsimp only [term]
    rw [Finset.prod_mul_distrib]
    dsimp [eps]
    ring
  have integrableTerm (s t : P) : Integrable (term s t) (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (fun i => h (s i) (t i))).const_mul _
  have inner (s t : P) :
      (∫ x : Fin r → X, term s t x ∂(Measure.pi fun _ => μ)) =
        eps s * (eps t * ∏ i, C (t i) (s i)) := by
    dsimp only [term]
    rw [integral_const_mul]
    rw [integral_fintype_prod_eq_prod (fun i u => F (s i) u * G (t i) u)]
    simp [C, mul_assoc]
  have row (s : P) : (∑ t : P, eps s * (eps t * ∏ i, C (t i) (s i))) = C.det := by
    rw [← Finset.mul_sum]
    have pack : (∑ t : P, eps t * ∏ i, C (t i) (s i)) = (C.submatrix id s).det := by
      rw [Matrix.det_apply']; rfl
    rw [pack, Matrix.det_permute']
    change eps s * (eps s * C.det) = C.det
    have hs : eps s * eps s = 1 := by
      dsimp [eps]
      norm_cast
      rw [Int.units_mul_self]; rfl
    rw [← mul_assoc, hs, one_mul]
  constructor
  · simp_rw [expanded]
    exact integrable_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => integrableTerm s t))
  simp_rw [expanded]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => integrableTerm s t))]
  simp_rw [integral_finsetSum _ (fun t _ => integrableTerm _ t), inner, row]
  simp only [Finset.sum_const, Finset.card_univ, P, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have tr : C = (Matrix.of (fun i j => ∫ u, F i u * G j u ∂μ)).transpose := rfl
  rw [tr, Matrix.det_transpose]

open A181199.OrderVolume Set

/-- For a symmetric integrand, the unit cube consists of `r!` congruent
integration chambers. Coordinate ties have zero volume. -/
theorem cube_integral_symmetric {r : ℕ} (f : (Fin r → ℝ) → ℝ)
    (hf : IntegrableOn f (cube (Fin r))) (hsym : ∀ x (s : Equiv.Perm (Fin r)), f (x ∘ s) = f x) :
    (∫ x in cube (Fin r), f x) = (r.factorial : ℝ) * ∫ x in chamber (Equiv.refl (Fin r)), f x := by
  classical
  have eq_ch (e : Equiv.Perm (Fin r)) :
      (∫ x in chamber e, f x) = ∫ x in chamber (Equiv.refl (Fin r)), f x := by
    let g := MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) e
    have inv (x : Fin r → ℝ) : f (g x) = f x := by
      have eq : g x = x ∘ e.symm := by
        funext i
        obtain ⟨j,rfl⟩ := e.surjective i
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x j
      rw [eq, hsym]
    rw [chamber_preimage e]
    have eq := (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) e).setIntegral_preimage_emb
      g.measurableEmbedding f (chamber (Equiv.refl (Fin r)))
    change (∫ x in g ⁻¹' chamber (Equiv.refl (Fin r)), f (g x)) = _ at eq
    simpa only [inv] using eq
  have cov := ae_chamber_partition (Equiv.refl (Fin r))
  simp only [Finset.mem_univ, iUnion_true] at cov
  rw [← setIntegral_congr_set cov, integral_iUnion_fintype (fun e => measurable_chamber e)
    (fun e g heg => disjoint_chambers e g heg) (fun e => hf.mono_set (fun _ h => h.1))]
  simp [eq_ch, Fintype.card_perm]

private theorem evalDet_perm {r : ℕ} {X : Type*} (F : Fin r → X → ℝ)
    (x : Fin r → X) (s : Equiv.Perm (Fin r)) :
    evalDet F (x ∘ s) = ((Equiv.Perm.sign s : ℤ) : ℝ) * evalDet F x :=
  Matrix.det_permute' s (Matrix.of (fun i j => F i (x j)))

/-- Ordered-column Andréief: the factorial in the full product-measure
identity cancels the number of coordinate orderings in the unit cube. -/
theorem ordered_integral {r : ℕ} (F G : Fin r → ℝ → ℝ)
    (h : ∀ i j, IntegrableOn (fun u => F i u * G j u) (Icc 0 1)) :
    (∫ x in chamber (Equiv.refl (Fin r)), evalDet F x * evalDet G x) =
      (Matrix.of (fun i j => ∫ u in Icc (0:ℝ) 1, F i u * G j u)).det := by
  have hμ : volume.restrict (cube (Fin r)) =
      Measure.pi (fun _ : Fin r => volume.restrict (Icc (0:ℝ) 1)) := by
    rw [cube, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  obtain ⟨hi, main⟩ := integral_det_mul_det (volume.restrict (Icc (0:ℝ) 1)) F G h
  rw [← hμ] at hi main
  have hsym (x : Fin r → ℝ) (s : Equiv.Perm (Fin r)) :
      evalDet F (x ∘ s) * evalDet G (x ∘ s) = evalDet F x * evalDet G x := by
    rw [evalDet_perm, evalDet_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h1 | h1 <;> simp [h1]
  have unit := cube_integral_symmetric _ hi hsym
  rw [unit] at main
  exact mul_left_cancel₀ (by positivity : (r.factorial : ℝ) ≠ 0) main

open A181199.Volterra

/-- Matrix of Volterra kernels between two columns. -/
noncomputable def kernelMatrix {r : ℕ} (p : ℕ) (x y : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => kernel p (x i) (y j)

private theorem kernel_product_integrable (p : ℕ) (x y : ℝ) :
    IntegrableOn (fun z => kernel p x z * kernel 0 z y) (Icc 0 1) := by
  let f := fun z : ℝ => (z-x)^p / p.factorial
  have cont : Continuous f := by fun_prop
  have hi := (cont.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).indicator (t := Ioo x y) measurableSet_Ioo
  have eq : (fun z => kernel p x z * kernel 0 z y) = (Ioo x y).indicator f := by
    funext z
    by_cases hx : x < z <;> by_cases hy : z < y <;> simp [kernel, Set.indicator, hx, hy, f]
  rw [eq]
  exact hi

private theorem kernel_step_unit (p : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
    (∫ z in Icc (0:ℝ) 1, kernel p x z * kernel 0 z y) = kernel (p+1) x y := by
  rw [← convolution_right]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_cases h : x < z ∧ z < y
  · exact (hz ⟨hx.trans h.1.le, h.2.le.trans hy⟩).elim
  · by_cases hxz : x < z
    · have hzy : ¬ z < y := fun hz => h ⟨hxz,hz⟩
      simp [kernel, hzy]
    · simp [kernel, hxz]

/-- Eliminating an ordered intermediate column raises the Volterra exponent.
This is the one-column integration step in the tableau proof. -/
theorem collapse_column {r : ℕ} (p : ℕ) (x y : Fin r → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, y j ≤ 1) :
    (∫ z in chamber (Equiv.refl (Fin r)), (kernelMatrix p x z).det * (kernelMatrix 0 z y).det) =
      (kernelMatrix (p+1) x y).det := by
  let F := fun i z => kernel p (x i) z
  let G := fun j z => kernel 0 z (y j)
  have eq (z : Fin r → ℝ) : evalDet G z = (kernelMatrix 0 z y).det :=
    Matrix.det_transpose (kernelMatrix 0 z y)
  have idn := ordered_integral F G (fun i j => kernel_product_integrable p (x i) (y j))
  simp_rw [eq] at idn
  have result : Matrix.of (fun i j => ∫ z in Icc (0:ℝ) 1, F i z * G j z) =
      kernelMatrix (p+1) x y := by
    ext i j
    exact kernel_step_unit p (x i) (y j) (hx i) (hy j)
  rw [result] at idn
  exact idn

/-- A chain with `p` ordered intermediate columns and fixed endpoints. -/
noncomputable def chain {r : ℕ} : ℕ → (Fin r → ℝ) → (Fin r → ℝ) → ℝ
  | 0, x, y => (kernelMatrix 0 x y).det
  | p+1, x, y => ∫ z in chamber (Equiv.refl (Fin r)), chain p x z * (kernelMatrix 0 z y).det

/-- Eliminate every intermediate column of a chain. Only its endpoints remain. -/
theorem collapse_chain {r : ℕ} (p : ℕ) (x y : Fin r → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, y j ≤ 1) :
    chain p x y = (kernelMatrix p x y).det := by
  induction p generalizing y with
  | zero => rfl
  | succ p ih =>
    rw [chain, ← collapse_column p x y hx hy]
    apply setIntegral_congr_fun (measurable_chamber _)
    intro z hz
    exact congrArg (fun u => u * (kernelMatrix 0 z y).det) (ih z hz.1.2)

end A181199.Andreief
