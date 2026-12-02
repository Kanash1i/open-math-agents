import ShortCycles
import Canonical

/-! Reindex and factor integrals of components on the product probability cube. -/
namespace A181199.ComponentMeasure
open A181199.Paths MeasureTheory

/-- Reindex all cube axes by a bijection. A component may use an arbitrary finite label type. -/
theorem axes {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : (I → ℝ) → ℝ) :
    (∫ x, f (x ∘ e) ∂Measure.pi (fun _ : J => unitMeasure)) =
      ∫ x, f x ∂Measure.pi (fun _ : I => unitMeasure) := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
  have h := (measurePreserving_piCongrLeft (fun _ : J => unitMeasure) e).symm.integral_comp' f
  have ev (x : J → ℝ) : g.symm x = x ∘ e := by
    funext i
    have v := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e (g.symm x) i
    rw [show MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e (g.symm x) = x from
      g.apply_symm_apply x] at v
    exact v.symm
  change (∫ x, f (g.symm x) ∂_) = _ at h
  simpa only [ev] using h

/-- Join two coordinate blocks to recover the cube integral of an arbitrary joint integrand.
The left block uses castAdd and the right one uses natAdd. -/
theorem joint_blocks {a b : ℕ} (f : (Fin a → ℝ) → (Fin b → ℝ) → ℝ) :
    (∫ x, f (x ∘ Fin.castAdd b) (x ∘ Fin.natAdd a) ∂cubeMeasure (a+b)) =
      ∫ x, f x.1 x.2 ∂(cubeMeasure a).prod (cubeMeasure b) := by
  let F (x : Fin a ⊕ Fin b → ℝ) := f (x ∘ Sum.inl) (x ∘ Sum.inr)
  have h1 := axes (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)) F
  have h2 := (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => unitMeasure)).integral_comp' F
  exact h1.trans h2.symm

theorem iterated_blocks {a b : ℕ} (f : (Fin a → ℝ) → (Fin b → ℝ) → ℝ)
    (hi : Integrable (fun x => f x.1 x.2) ((cubeMeasure a).prod (cubeMeasure b))) :
    (∫ x, f (x ∘ Fin.castAdd b) (x ∘ Fin.natAdd a) ∂cubeMeasure (a+b)) =
      ∫ u, ∫ v, f u v ∂cubeMeasure b ∂cubeMeasure a :=
  (joint_blocks f).trans (integral_prod _ hi)

/-- Independent groups of axes give the product of their component integrals.
The groups can have size zero. -/
theorem blocks {a b : ℕ} (f : (Fin a → ℝ) → ℝ) (g : (Fin b → ℝ) → ℝ) :
    (∫ x, f (x ∘ Fin.castAdd b) * g (x ∘ Fin.natAdd a) ∂cubeMeasure (a+b)) =
      (∫ x, f x ∂cubeMeasure a) * (∫ x, g x ∂cubeMeasure b) := by
  rw [joint_blocks (fun x y => f x * g y)]
  exact integral_prod_mul f g

/-- Reflection exchanges every source and sink, including pinned endpoints. -/
theorem reflect {r : ℕ} (f : (Fin r → ℝ) → ℝ) :
    (∫ x, f (1-x) ∂cubeMeasure r) = ∫ x, f x ∂cubeMeasure r := by
  rw [A181199.ShortCycles.cubeMeasure_eq]
  exact A181199.ShortCycles.reflect_cube f

end A181199.ComponentMeasure
