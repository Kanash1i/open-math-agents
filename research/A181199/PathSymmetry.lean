import Canonical

namespace A181199.Paths
open MeasureTheory Finset
open A181199.Volterra

/-- Reflect the unit interval exactly when the selected turning vertex is a peak. -/
def flipAt (r : ℕ) (x : ℝ) : ℝ := if Even r then 1-x else x

theorem kernel_reflect (p : ℕ) (x y : ℝ) :
    kernel p (1-x) (1-y) = kernel p y x := by
  simp [kernel,show 1-y-(1-x) = x-y by ring]

private theorem reflection_preserves : MeasurePreserving (fun x : ℝ => 1-x) unitMeasure unitMeasure := by
  have pre : (fun x : ℝ => 1-x) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext x; simp only [Set.mem_preimage,Set.mem_Icc]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have mp := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  rw [pre] at mp
  simpa only [unitMeasure,restrict_Ioc_eq_restrict_Icc] using mp

/-- An arbitrary finite product of interval coordinates is invariant under simultaneous reflection. -/
theorem integral_flipped {ι : Type*} [Fintype ι] (r : ℕ) (f : (ι → ℝ) → ℝ) :
    (∫ x, f (fun k => flipAt r (x k)) ∂Measure.pi (fun _ => unitMeasure)) =
      ∫ x, f x ∂Measure.pi (fun _ => unitMeasure) := by
  by_cases he : Even r
  · simp only [flipAt,if_pos he]
    let e := MeasurableEquiv.piCongrRight (fun _ : ι => (Homeomorph.subLeft (1:ℝ)).toMeasurableEquiv)
    have mp : MeasurePreserving e (Measure.pi (fun _ => unitMeasure)) (Measure.pi (fun _ => unitMeasure)) :=
      measurePreserving_pi (fun _ => unitMeasure) (fun _ => unitMeasure) (fun _ => reflection_preserves)
    exact mp.integral_comp' f
  · simp [flipAt,he]

theorem integral_reindexed {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (f : (κ → ℝ) → ℝ) :
    (∫ x, f (fun k => x (e.symm k)) ∂Measure.pi (fun _ => unitMeasure)) =
      ∫ y, f y ∂Measure.pi (fun _ => unitMeasure) := by
  have eq (x : ι → ℝ) : (fun k => x (e.symm k)) =
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x := by
    ext k
    obtain ⟨a,rfl⟩ := e.surjective k
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  simp_rw [eq]
  exact (measurePreserving_piCongrLeft (fun _ => unitMeasure) e).integral_comp' f

private theorem vertex_reverse {r h : ℕ} (hh : h ≤ r+1) (x : Fin r → ℝ) :
    vertex (cap r) (fun k => flipAt r (x k.rev)) h =
      flipAt r (vertex (cap r) x (r+1-h)) := by
  by_cases hzero : h=0
  · subst h
    by_cases he : Even r <;> simp [vertex,cap,flipAt,he]
  by_cases hend : h=r+1
  · subst h
    by_cases he : Even r <;> simp [vertex,cap,flipAt,he]
  have hi : h-1 < r := by omega
  have hr : r+1-h ≠ 0 := by omega
  have hi' : (r+1-h)-1 < r := by omega
  simp only [vertex,if_neg hzero,if_neg hr,dif_pos hi,dif_pos hi']
  congr 2
  apply Fin.ext
  rw [Fin.val_rev]; dsimp; omega

private theorem edge_reverse {r h : ℕ} (hh : h < r+1) (p : ℕ) (x : Fin r → ℝ) :
    edge h p (vertex (cap r) (fun k => flipAt r (x k.rev))) =
      edge (r-h) p (vertex (cap r) x) := by
  simp only [edge,vertex_reverse (show h ≤ r+1 by omega),vertex_reverse (show h+1 ≤ r+1 by omega),
    show r+1-h = r-h+1 by omega,show r+1-(h+1) = r-h by omega,Nat.even_sub (show h ≤ r by omega)]
  by_cases a : Even r <;> by_cases b : Even h <;> simp [a,b,flipAt,kernel_reflect]

theorem pathWeight_reverse (r : ℕ) (p : ℕ → ℕ) (x : Fin r → ℝ) :
    pathWeight (r+1) (reversedP (r+1) p) (vertex (cap r) (fun k => flipAt r (x k.rev))) =
      pathWeight (r+1) p (vertex (cap r) x) := by
  unfold pathWeight
  rw [← prod_range_reflect (fun k => edge k (p k) (vertex (cap r) x)) (r+1)]
  apply prod_congr rfl
  intro h hh
  simpa [reversedP] using edge_reverse (mem_range.mp hh) (p (r-h)) x

theorem canonicalI_reverse (l : ℕ) (p : ℕ → ℕ) : canonicalI l (reversedP l p) = canonicalI l p := by
  cases l with
  | zero => simp [canonicalI]
  | succ r =>
    rw [canonicalI_succ,canonicalI_succ]
    let f (x : Fin r → ℝ) := pathWeight (r+1) (reversedP (r+1) p) (vertex (cap r) x)
    change (∫ x, f x ∂cubeMeasure r) = _
    calc
      _ = ∫ x, f (fun k => flipAt r (x k)) ∂cubeMeasure r := (integral_flipped r f).symm
      _ = ∫ x, f (fun k => flipAt r (x k.rev)) ∂cubeMeasure r :=
        (integral_reindexed (Fin.revPerm (n := r)) (fun x => f (fun k => flipAt r (x k)))).symm
      _ = _ := by simp only [f,pathWeight_reverse,pathIntegral]

theorem scaledI_reverse (n l : ℕ) (p : ℕ → ℕ) : scaledI n l (reversedP l p) = scaledI n l p := by
  unfold scaledI
  rw [canonicalI_reverse]

#print axioms scaledI_reverse
end A181199.Paths
