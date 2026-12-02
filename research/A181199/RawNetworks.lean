import MatchingExpansion
import NetworkComponents

namespace A181199.Networks
open MeasureTheory Set A181199.Paths A181199.OrderVolume A181199.Volterra
open A181199.MatchingExpansion A181199.SignedFormula A181199.ComponentMeasure

/-- First occurrences occupy the right coordinate block and last occurrences
the left, so product integration puts the x integral on the inside. -/
def raw {k : ℕ} (s t : Term k) : List (Arrow (k+k)) :=
  (t.edges.map (fun e => ⟨.var (Fin.castAdd k e.1),.var (Fin.castAdd k e.2),⟨0,0⟩⟩)) ++
  (s.edges.map (fun e => ⟨.var (Fin.natAdd k e.1),.var (Fin.natAdd k e.2),⟨0,0⟩⟩)) ++
  List.ofFn (fun i : Fin k => ⟨.var (Fin.natAdd k i),.var (Fin.castAdd k i),⟨1,0⟩⟩)

theorem raw_weight {k : ℕ} (s t : Term k) (n : ℕ) (x : Fin (k+k) → ℝ) :
    weight n (raw s t) x =
      linkWeight t (x ∘ Fin.castAdd k) *
      (linkWeight s (x ∘ Fin.natAdd k) * prodKernel n (x ∘ Fin.natAdd k) (x ∘ Fin.castAdd k)) := by
  simp [weight,raw,List.map_map,Function.comp_def,Arrow.eval,Node.eval,Power.val,
    List.prod_ofFn,linkWeight,prodKernel]

theorem value_raw {k : ℕ} (s t : Term k) (n : ℕ) :
    value n (raw s t) = termIntegral n s t := by
  let D := cube (Fin k)
  let F (y x : Fin k → ℝ) := linkWeight t y * (linkWeight s x * prodKernel n x y)
  have hm : Measurable (fun z : (Fin k → ℝ) × (Fin k → ℝ) => F z.1 z.2) := by
    exact ((links_meas t).comp measurable_fst).mul (((links_meas s).comp measurable_snd).mul
      (Finset.measurable_prod _ (fun i _ => measure_kernel n
        ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply i).comp measurable_fst))))
  have hi : Integrable (fun z : (Fin k → ℝ) × (Fin k → ℝ) => F z.1 z.2)
      ((cubeMeasure k).prod (cubeMeasure k)) := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    have hd : ∀ᵐ x ∂cubeMeasure k, x ∈ D := by
      filter_upwards [cube_in_unit k] with x hx
      exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=cubeMeasure k) (ν:=cubeMeasure k)).ae hd),
      ((Measure.quasiMeasurePreserving_snd (μ:=cubeMeasure k) (ν:=cubeMeasure k)).ae hd)] with z hy hx
    change ‖linkWeight t z.1 * (linkWeight s z.2 * prodKernel n z.2 z.1)‖ ≤ 1
    rw [norm_mul,norm_mul]
    exact mul_le_one₀ (links_bound t _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_one₀ (links_bound s _) (norm_nonneg _) (prod_bound hx hy))
  calc
    _ = ∫ z, F (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd k) ∂cubeMeasure (k+k) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (raw_weight s t n)
    _ = ∫ y, ∫ x, F y x ∂cubeMeasure k ∂cubeMeasure k := iterated_blocks F hi
    _ = _ := by
      simp only [F,integral_const_mul,A181199.ShortCycles.cubeMeasure_eq,termIntegral]

end A181199.Networks
