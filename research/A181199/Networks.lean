import CubeSlice
import FreeEndpoints
import SignedFormula

/-! Finite products of directed Volterra kernels. A power is affine in the
width parameter, so changes to the graph can be checked independently of the
width. A vertex can be integrated, or fixed to either end of the unit interval. -/
namespace A181199.Networks
open MeasureTheory Set A181199.Paths A181199.Volterra A181199.SignedFormula

inductive Node (d : ℕ) where
  | low
  | high
  | var (i : Fin d)
  deriving DecidableEq, Repr

structure Power where
  slope : ℕ
  offset : ℕ
  deriving DecidableEq, Repr

def Power.val (p : Power) (n : ℕ) : ℕ := p.slope*n+p.offset

structure Arrow (d : ℕ) where
  src : Node d
  dst : Node d
  power : Power
  deriving DecidableEq, Repr

def Node.eval {d : ℕ} (v : Node d) (x : Fin d → ℝ) : ℝ :=
  match v with
  | .low => 0
  | .high => 1
  | .var i => x i

noncomputable def Arrow.eval {d : ℕ} (e : Arrow d) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  kernel (e.power.val n) (e.src.eval x) (e.dst.eval x)

noncomputable def weight {d : ℕ} (n : ℕ) (g : List (Arrow d)) (x : Fin d → ℝ) : ℝ :=
  (g.map (fun e => e.eval n x)).prod

noncomputable def value {d : ℕ} (n : ℕ) (g : List (Arrow d)) : ℝ :=
  ∫ x, weight n g x ∂cubeMeasure d

theorem Node.measurable {d : ℕ} (v : Node d) : Measurable v.eval := by
  cases v with
  | low | high => exact measurable_const
  | var i => exact measurable_pi_apply i

theorem Node.in_unit {d : ℕ} (v : Node d) {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    v.eval x ∈ Icc (0:ℝ) 1 := by
  cases v with
  | low | high => simp [Node.eval]
  | var i => exact hx i

theorem weight_measurable {d : ℕ} (n : ℕ) (g : List (Arrow d)) :
    Measurable (weight n g) := by
  induction g with
  | nil => exact measurable_const
  | cons e g ih => exact (measure_kernel _ e.src.measurable e.dst.measurable).mul ih

theorem weight_bound {d : ℕ} (n : ℕ) (g : List (Arrow d)) {x : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) : ‖weight n g x‖ ≤ 1 := by
  induction g with
  | nil => simp [weight]
  | cons e g ih =>
    change ‖e.eval n x * weight n g x‖ ≤ 1
    rw [norm_mul]
    have h := kernel_in_unit (e.power.val n) (e.src.in_unit hx) (e.dst.in_unit hx)
    apply mul_le_one₀ _ (norm_nonneg _) ih
    change ‖kernel _ _ _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

theorem weight_integrable {d : ℕ} (n : ℕ) (g : List (Arrow d)) :
    Integrable (weight n g) (cubeMeasure d) := by
  apply (integrable_const (1:ℝ)).mono' (weight_measurable n g).aestronglyMeasurable
  filter_upwards [cube_in_unit d] with x hx
  exact weight_bound n g hx

theorem value_perm {d : ℕ} {g h : List (Arrow d)} (n : ℕ) (e : g.Perm h) :
    value n g = value n h := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (e.map (fun a : Arrow d => Arrow.eval a n x)).prod_eq)

end A181199.Networks
