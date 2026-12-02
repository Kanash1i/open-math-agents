import Volterra

/-! The two local integration-by-parts identities at an interior peak or
valley, as used in §3 of minimumnz's analysis of A181199. -/
namespace A181199.Volterra
open Set MeasureTheory

private noncomputable def dp (p : ℕ) (x t : ℝ) := (t-x)^p / p.factorial

private theorem dp_deriv (p : ℕ) (x t : ℝ) :
    HasDerivAt (dp (p+1) x) (dp p x t) t := by
  have h := ((((hasDerivAt_id t).sub_const x).pow (p+1)).div_const ((p+1).factorial : ℝ))
  have c : ((p+1 : ℕ) : ℝ)*(t-x)^p / ((p+1).factorial : ℝ) = dp p x t := by
    simp only [dp,Nat.factorial_succ,Nat.cast_mul]
    field_simp
  change HasDerivAt (dp (p+1) x) (((p+1:ℕ):ℝ)*(t-x)^(p+1-1)*1/((p+1).factorial:ℝ)) t at h
  simpa only [Nat.add_sub_cancel,mul_one,c] using h

private theorem kernel_succ_eq_dp (p : ℕ) {x t : ℝ} (ht : x ≤ t) :
    kernel (p+1) x t = dp (p+1) x t := by
  rcases lt_or_eq_of_le ht with h|rfl 
  · simp [kernel,dp,h]
  · simp [kernel,dp]

/-- Integrating at a peak splits a path at the upper endpoint, increasing
the incident exponents. This includes exponents zero. -/
theorem pin_peak (p q : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, kernel p x t * kernel (q+1) y t +
      kernel (p+1) x t * kernel q y t) =
      kernel (p+1) x 1 * kernel (q+1) y 1 := by
  let z := max x y
  let F := fun t => dp p x t * dp (q+1) y t + dp (p+1) x t * dp q y t
  have hz0 : 0 ≤ z := hx.1.trans (le_max_left _ _)
  have hz1 : z ≤ 1 := max_le hx.2 hy.2
  have restrict :
      (∫ t in (0:ℝ)..1, kernel p x t * kernel (q+1) y t +
        kernel (p+1) x t * kernel q y t) = ∫ t in z..1, F t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), intervalIntegral.integral_of_le hz1]
    calc
      _ = ∫ t in Ioc (0:ℝ) 1, (Ioi z).indicator F t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t _
        by_cases hit : z<t
        · have ex : x<t := (le_max_left x y).trans_lt hit
          have ey : y<t := (le_max_right x y).trans_lt hit
          simp [indicator_of_mem (show t ∈ Ioi z from hit), F, kernel, dp, ex, ey]
        · have alt : ¬x<t ∨ ¬y<t := by
            by_contra! hh
            exact hit (max_lt hh.1 hh.2)
          rcases alt with h|h <;> simp [indicator_of_notMem (show t ∉ Ioi z from hit),kernel,h]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Ioi]
        have setEq : Ioc (0:ℝ) 1 ∩ Ioi z = Ioc z 1 := by
          ext t
          exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hz0.trans_lt h.1,h.2⟩,h.1⟩⟩
        rw [setEq]
  have ftc : (∫ t in z..1, F t) =
      dp (p+1) x 1 * dp (q+1) y 1 - dp (p+1) x z * dp (q+1) y z := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => dp (p+1) x t * dp (q+1) y t)
    · intro t _
      exact (dp_deriv p x t).mul (dp_deriv q y t)
    · apply Continuous.intervalIntegrable
      unfold F dp
      fun_prop
  rw [restrict, ftc, kernel_succ_eq_dp _ hx.2, kernel_succ_eq_dp _ hy.2]
  rcases le_total x y with h|h
  · simp [z,max_eq_right h,dp]
  · simp [z,max_eq_left h,dp]

private theorem reflected_kernel (p : ℕ) (a b : ℝ) :
    kernel p (1-b) (1-a) = kernel p a b := by
  simp [kernel,show 1-a-(1-b)=b-a by ring]

/-- Integrating at a valley splits the path at the lower endpoint. -/
theorem pin_valley (p q : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, kernel p t x * kernel (q+1) t y +
      kernel (p+1) t x * kernel q t y) =
      kernel (p+1) 0 x * kernel (q+1) 0 y := by
  have xr : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have yr : 1-y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have ch := intervalIntegral.integral_comp_sub_left
    (fun t => kernel p (1-x) t * kernel (q+1) (1-y) t + kernel (p+1) (1-x) t * kernel q (1-y) t)
    (a:=(0:ℝ)) (b:=1) 1
  simp only [sub_self,sub_zero,reflected_kernel] at ch
  rw [ch,pin_peak _ _ xr yr]
  simpa using congrArg₂ (· * ·) (reflected_kernel (p+1) 0 x) (reflected_kernel (q+1) 0 y)

#print axioms pin_peak
#print axioms pin_valley
end A181199.Volterra
