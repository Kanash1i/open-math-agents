import Mathlib

/-!
# Scalar Volterra convolutions for the A181199 proof

These are the two scalar kernel integrations used by minimumnz in §§1–2 of
the five-row tableau proof, including zero exponents and unordered endpoints.
-/
namespace A181199.Volterra

open MeasureTheory Set

/-- The positive divided power, supported strictly above the diagonal. -/
noncomputable def kernel (p : ℕ) (x y : ℝ) : ℝ :=
  if x < y then (y-x)^p / p.factorial else 0

private theorem integrate_divided_power (p : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, u^p / p.factorial) = t^(p+1) / (p+1).factorial := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow,
    zero_pow (Nat.succ_ne_zero p), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  rw [mul_inv_rev]
  ring

/-- With two ordered endpoints, an intervening point is confined to the
open interval between them. For reversed or equal endpoints the integral vanishes. -/
private theorem localize (p q : ℕ) (x y : ℝ) :
    (∫ t : ℝ, kernel p x t * kernel q t y) =
    ∫ t in Ioo x y, ((t-x)^p / p.factorial) * ((y-t)^q / q.factorial) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases hxt : x < t <;> by_cases hty : t < y <;>
    simp [kernel, hxt, hty, Set.indicator, Set.mem_Ioo]

/-- Integrating out a free source increments the divided-power exponent. -/
theorem convolution_left (p : ℕ) (x y : ℝ) :
    (∫ t : ℝ, kernel 0 x t * kernel p t y) = kernel (p+1) x y := by
  rw [localize]
  by_cases h : x < y
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, kernel, if_pos h]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^p / p.factorial) y,
      sub_self, integrate_divided_power]
  · simp [kernel, h]

/-- Integrating out a free sink increments the divided-power exponent. -/
theorem convolution_right (p : ℕ) (x y : ℝ) :
    (∫ t : ℝ, kernel p x t * kernel 0 t y) = kernel (p+1) x y := by
  rw [localize]
  by_cases h : x < y
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, kernel, if_pos h]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^p / p.factorial) x,
      sub_self, integrate_divided_power]
  · simp [kernel, h]

end A181199.Volterra
