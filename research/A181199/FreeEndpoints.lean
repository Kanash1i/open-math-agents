import Volterra

/-! Free-endpoint integrations and the explicit two-edge Volterra cycle. -/
namespace A181199.FreeEndpoints

open A181199.Volterra MeasureTheory Set

theorem free_start (p : ℕ) {y : ℝ} (hy : y ∈ Icc 0 1) :
    (∫ t in Icc (0:ℝ) 1, kernel p t y) = kernel (p+1) 0 y := by
  rw [← convolution_left]
  have supp : (∫ t in Icc (0:ℝ) 1, kernel 0 0 t * kernel p t y) =
      ∫ t, kernel 0 0 t * kernel p t y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_cases ha : 0 < t
    · have hb : ¬ t < y := fun h => ht ⟨ha.le,h.le.trans hy.2⟩
      simp [kernel,hb]
    · simp [kernel,ha]
  rw [← supp, setIntegral_congr_set (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=1)).symm,
    setIntegral_congr_set (f:=fun t => kernel 0 0 t * kernel p t y) (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=1)).symm]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp [kernel, ht.1]

theorem free_end (p : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ t in Icc (0:ℝ) 1, kernel p x t) = kernel (p+1) x 1 := by
  rw [← convolution_right]
  have supp : (∫ t in Icc (0:ℝ) 1, kernel p x t * kernel 0 t 1) =
      ∫ t, kernel p x t * kernel 0 t 1 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_cases ha : t < 1
    · have hb : ¬ x < t := fun h => ht ⟨hx.1.trans h.le, ha.le⟩
      simp [kernel,hb]
    · simp [kernel,ha]
  rw [← supp, setIntegral_congr_set (Ico_ae_eq_Icc (a:=(0:ℝ)) (b:=1)).symm,
    setIntegral_congr_set (f:=fun t => kernel p x t * kernel 0 t 1) (Ico_ae_eq_Icc (a:=(0:ℝ)) (b:=1)).symm]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  simp [kernel, ht.2]

/-- Integrate both endpoints of a single edge. -/
theorem single_edge (p : ℕ) :
    (∫ y in Icc (0:ℝ) 1, ∫ x in Icc (0:ℝ) 1, kernel p x y) = 1 / ((p+2).factorial : ℝ) := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => free_start p hy), free_end (p+1) (by simp)]
  simp [kernel]

theorem parallel_edges (p q : ℕ) (x y : ℝ) :
    kernel p x y * kernel q x y =
      ((p+q).factorial : ℝ) / ((p.factorial:ℝ)*q.factorial) * kernel (p+q) x y := by
  by_cases h : x < y
  · simp only [kernel,if_pos h,pow_add]
    have h0 : (((p+q).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · simp [kernel,h]

/-- Closed value of the cycle with one source and one sink joined by two edges. -/
theorem two_edge_cycle (p q : ℕ) :
    (∫ y in Icc (0:ℝ) 1, ∫ x in Icc (0:ℝ) 1, kernel p x y * kernel q x y) =
      1 / ((p.factorial:ℝ) * q.factorial * (p+q+1:ℕ) * (p+q+2:ℕ)) := by
  simp_rw [parallel_edges p q, integral_const_mul]
  rw [single_edge, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

end A181199.FreeEndpoints
