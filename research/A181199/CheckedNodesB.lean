import CheckedNodesA

namespace A181199.CertifiedPathOracle
open A181199.PathExpression A181199.PathExpression.DAG A181199.PathOracle A181199.RationalPathCheck
open Finset
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem weights40 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,0,0] 2 z vs = value x (⟨[1],[24,3]⟩ : Fraction) * z + value x (⟨[-8,-1],[24,3]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[24,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0] + ∑ j : Fin 2, factor (x+7) [0,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat40 (x : ℝ) (hx : 0 ≤ x) : node40 (x+7) = render x row_40 := by
  unfold node40
  rw [flat39 x hx, flat32 x hx, flat37 x hx, flat35 x hx]
  apply rowEq
  · simp only [rowRule,weights40 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_39.unit)) (.mul (.lit ⟨[-8,-1],[24,3]⟩) (.mul (.lit row_32.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[16,2],[24,3]⟩) (.mul (.lit row_35.unit) (.lit row_32.unit))))) (target := row_40.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights40 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_39.three)) (.mul (.lit ⟨[-8,-1],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[16,2],[24,3]⟩) (.lit qZero)))) (target := row_40.three) (by decide +kernel) hx))
  · simp only [rowRule,weights40 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_39.five)) (.mul (.lit ⟨[-8,-1],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[16,2],[24,3]⟩) (.lit qZero)))) (target := row_40.five) (by decide +kernel) hx))

private theorem weights41 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,0,0] 1 z vs = value x (⟨[-1],[24,3]⟩ : Fraction) * z + value x (⟨[8,1],[24,3]⟩ : Fraction) * vs 0 + value x (⟨[8,1],[24,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,0] + ∑ j : Fin 2, factor (x+7) [0,0,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat41 (x : ℝ) (hx : 0 ≤ x) : node41 (x+7) = render x row_41 := by
  unfold node41
  rw [flat39 x hx, flat32 x hx, flat37 x hx, flat35 x hx]
  apply rowEq
  · simp only [rowRule,weights41 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[24,3]⟩) (.lit row_39.unit)) (.mul (.lit ⟨[8,1],[24,3]⟩) (.mul (.lit row_32.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[8,1],[24,3]⟩) (.mul (.lit row_35.unit) (.lit row_32.unit))))) (target := row_41.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights41 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[24,3]⟩) (.lit row_39.three)) (.mul (.lit ⟨[8,1],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[24,3]⟩) (.lit qZero)))) (target := row_41.three) (by decide +kernel) hx))
  · simp only [rowRule,weights41 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[24,3]⟩) (.lit row_39.five)) (.mul (.lit ⟨[8,1],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[24,3]⟩) (.lit qZero)))) (target := row_41.five) (by decide +kernel) hx))

private theorem weights42 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-1,0] 0 z vs = value x (⟨[1],[22,3]⟩ : Fraction) * z + value x (⟨[15,2],[22,3]⟩ : Fraction) * vs 0 + value x (⟨[-8,-1],[22,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-1,0] + ∑ j : Fin 2, factor (x+7) [-1,-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat42 (x : ℝ) (hx : 0 ≤ x) : node42 (x+7) = render x row_42 := by
  unfold node42
  rw [flat28 x hx, flat0 x hx, flat34 x hx, flat3 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights42 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_28.unit)) (.mul (.lit ⟨[15,2],[22,3]⟩) (.mul (.lit row_0.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[-8,-1],[22,3]⟩) (.mul (.lit row_3.unit) (.lit row_32.unit))))) (target := row_42.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights42 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_28.three)) (.mul (.lit ⟨[15,2],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[22,3]⟩) (.lit qZero)))) (target := row_42.three) (by decide +kernel) hx))
  · simp only [rowRule,weights42 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_28.five)) (.mul (.lit ⟨[15,2],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[22,3]⟩) (.lit qZero)))) (target := row_42.five) (by decide +kernel) hx))

private theorem weights43 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,-1,0] 2 z vs = value x (⟨[1],[23,3]⟩ : Fraction) * z + value x (⟨[-8,-1],[23,3]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[23,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,-1,0] + ∑ j : Fin 2, factor (x+7) [0,-1,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat43 (x : ℝ) (hx : 0 ≤ x) : node43 (x+7) = render x row_43 := by
  unfold node43
  rw [flat42 x hx, flat32 x hx, flat34 x hx]
  apply rowEq
  · simp only [rowRule,weights43 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_42.unit)) (.mul (.lit ⟨[-8,-1],[23,3]⟩) (.mul (.lit row_32.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[15,2],[23,3]⟩) (.mul (.lit row_34.unit) (.lit row_32.unit))))) (target := row_43.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights43 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_42.three)) (.mul (.lit ⟨[-8,-1],[23,3]⟩) (.lit qZero))) (.mul (.lit ⟨[15,2],[23,3]⟩) (.lit qZero)))) (target := row_43.three) (by decide +kernel) hx))
  · simp only [rowRule,weights43 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_42.five)) (.mul (.lit ⟨[-8,-1],[23,3]⟩) (.lit qZero))) (.mul (.lit ⟨[15,2],[23,3]⟩) (.lit qZero)))) (target := row_43.five) (by decide +kernel) hx))

theorem flat44 (x : ℝ) (hx : 0 ≤ x) : node44 (x+7) = value x row_44.unit := by
  norm_num [node44,single,baseThree,baseFive,render,row_44,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> field_simp (disch := positivity) <;> ring

private theorem weights45 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,-1,1] 0 z vs = value x (⟨[1],[24,3]⟩ : Fraction) * z + value x (⟨[16,2],[24,3]⟩ : Fraction) * vs 0 + value x (⟨[-9,-1],[24,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,-1,1] + ∑ j : Fin 2, factor (x+7) [0,-1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat45 (x : ℝ) (hx : 0 ≤ x) : node45 (x+7) = render x row_45 := by
  unfold node45
  rw [flat43 x hx, flat32 x hx, flat35 x hx, flat34 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights45 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_43.unit)) (.mul (.lit ⟨[16,2],[24,3]⟩) (.mul (.lit row_32.unit) (.lit row_35.unit)))) (.mul (.lit ⟨[-9,-1],[24,3]⟩) (.mul (.lit row_34.unit) (.lit row_44.unit))))) (target := row_45.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights45 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_43.three)) (.mul (.lit ⟨[16,2],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[24,3]⟩) (.lit qZero)))) (target := row_45.three) (by decide +kernel) hx))
  · simp only [rowRule,weights45 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_43.five)) (.mul (.lit ⟨[16,2],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[24,3]⟩) (.lit qZero)))) (target := row_45.five) (by decide +kernel) hx))

theorem flat46 (x : ℝ) (hx : 0 ≤ x) : node46 (x+7) = render x row_46 := by
  exact flat28 x hx

private theorem weights47 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-2,-1,-1] 2 z vs = value x (⟨[1],[20,3]⟩ : Fraction) * z + value x (⟨[-6,-1],[20,3]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[20,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-1,-1] + ∑ j : Fin 2, factor (x+7) [-2,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat47 (x : ℝ) (hx : 0 ≤ x) : node47 (x+7) = render x row_47 := by
  unfold node47
  rw [flat24 x hx, flat1 x hx, flat25 x hx, flat26 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights47 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_24.unit)) (.mul (.lit ⟨[-6,-1],[20,3]⟩) (.mul (.lit row_1.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[13,2],[20,3]⟩) (.mul (.lit row_26.unit) (.lit row_0.unit))))) (target := row_47.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights47 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_24.three)) (.mul (.lit ⟨[-6,-1],[20,3]⟩) (.lit qZero))) (.mul (.lit ⟨[13,2],[20,3]⟩) (.lit qZero)))) (target := row_47.three) (by decide +kernel) hx))
  · simp only [rowRule,weights47 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_24.five)) (.mul (.lit ⟨[-6,-1],[20,3]⟩) (.lit qZero))) (.mul (.lit ⟨[13,2],[20,3]⟩) (.lit qZero)))) (target := row_47.five) (by decide +kernel) hx))

private theorem weights48 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-1,-1,-1] 3 z vs = value x (⟨[-1],[27,4]⟩ : Fraction) * z + value x (⟨[6,1],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[-13,-2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[20,3],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-2,-1,-1,-1] + ∑ j : Fin 3, factor (x+7) [-2,-1,-1,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat48 (x : ℝ) (hx : 0 ≤ x) : node48 (x+7) = render x row_48 := by
  unfold node48
  rw [flat1 x hx, flat46 x hx, flat26 x hx, flat25 x hx, flat47 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights48 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[-13,-2],[27,4]⟩) (.mul (.lit row_26.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.unit))))) (target := row_48.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights48 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.three)))) (.mul (.lit ⟨[-13,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.three))))) (target := row_48.three) (by decide +kernel) hx))
  · simp only [rowRule,weights48 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.five)))) (.mul (.lit ⟨[-13,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.five))))) (target := row_48.five) (by decide +kernel) hx))

private theorem weights49 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-1,-1,-1] 2 z vs = value x (⟨[1],[27,4]⟩ : Fraction) * z + value x (⟨[-6,-1],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-1,-1,-1] + ∑ j : Fin 3, factor (x+7) [-2,-1,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat49 (x : ℝ) (hx : 0 ≤ x) : node49 (x+7) = render x row_49 := by
  unfold node49
  rw [flat1 x hx, flat46 x hx, flat26 x hx, flat25 x hx, flat47 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights49 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-6,-1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[13,2],[27,4]⟩) (.mul (.lit row_26.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.unit))))) (target := row_49.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights49 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-6,-1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.three)))) (.mul (.lit ⟨[13,2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.three))))) (target := row_49.three) (by decide +kernel) hx))
  · simp only [rowRule,weights49 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-6,-1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.five)))) (.mul (.lit ⟨[13,2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.five))))) (target := row_49.five) (by decide +kernel) hx))

private theorem weights50 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-1,-1,-1] 1 z vs = value x (⟨[-1],[27,4]⟩ : Fraction) * z + value x (⟨[6,1],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[-7,-1],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-2,-1,-1,-1] + ∑ j : Fin 3, factor (x+7) [-2,-1,-1,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat50 (x : ℝ) (hx : 0 ≤ x) : node50 (x+7) = render x row_50 := by
  unfold node50
  rw [flat1 x hx, flat46 x hx, flat26 x hx, flat25 x hx, flat47 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights50 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[14,2],[27,4]⟩) (.mul (.lit row_26.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[-7,-1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.unit))))) (target := row_50.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights50 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.three)))) (.mul (.lit ⟨[14,2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-7,-1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.three))))) (target := row_50.three) (by decide +kernel) hx))
  · simp only [rowRule,weights50 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.five)))) (.mul (.lit ⟨[14,2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-7,-1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.five))))) (target := row_50.five) (by decide +kernel) hx))

theorem flat51 (x : ℝ) (hx : 0 ≤ x) : node51 (x+7) = render x row_51 := by
  exact flat31 x hx

private theorem weights52 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-2,-1] 3 z vs = value x (⟨[-1],[27,4]⟩ : Fraction) * z + value x (⟨[7,1],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[20,3],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-2,-1] + ∑ j : Fin 3, factor (x+7) [-1,-1,-2,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat52 (x : ℝ) (hx : 0 ≤ x) : node52 (x+7) = render x row_52 := by
  unfold node52
  rw [flat0 x hx, flat51 x hx, flat3 x hx, flat2 x hx, flat27 x hx]
  apply rowEq
  · simp only [rowRule,weights52 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_51.unit)))) (.mul (.lit ⟨[-14,-2],[27,4]⟩) (.mul (.lit row_3.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.unit))))) (target := row_52.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights52 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_51.three)))) (.mul (.lit ⟨[-14,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.three))))) (target := row_52.three) (by decide +kernel) hx))
  · simp only [rowRule,weights52 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_51.five)))) (.mul (.lit ⟨[-14,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.five))))) (target := row_52.five) (by decide +kernel) hx))

private theorem weights53 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-1,-1,-1] 0 z vs = value x (⟨[1],[27,4]⟩ : Fraction) * z + value x (⟨[21,3],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-1,-1,-1] + ∑ j : Fin 3, factor (x+7) [-2,-1,-1,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat53 (x : ℝ) (hx : 0 ≤ x) : node53 (x+7) = render x row_53 := by
  unfold node53
  rw [flat1 x hx, flat46 x hx, flat26 x hx, flat25 x hx, flat47 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights53 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[21,3],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[-14,-2],[27,4]⟩) (.mul (.lit row_26.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.unit))))) (target := row_53.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights53 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[21,3],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.three)))) (.mul (.lit ⟨[-14,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.three))))) (target := row_53.three) (by decide +kernel) hx))
  · simp only [rowRule,weights53 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[21,3],[27,4]⟩) (.mul (.lit row_1.unit) (.lit row_46.five)))) (.mul (.lit ⟨[-14,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_47.five))))) (target := row_53.five) (by decide +kernel) hx))

private theorem weights54 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-1,-1] 3 z vs = value x (⟨[-1],[28,4]⟩ : Fraction) * z + value x (⟨[7,1],[28,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[28,4]⟩ : Fraction) * vs 1 + value x (⟨[21,3],[28,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-1,-1] + ∑ j : Fin 3, factor (x+7) [-1,-1,-1,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat54 (x : ℝ) (hx : 0 ≤ x) : node54 (x+7) = render x row_54 := by
  unfold node54
  rw [flat0 x hx, flat46 x hx, flat3 x hx, flat25 x hx, flat28 x hx]
  apply rowEq
  · simp only [rowRule,weights54 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[-14,-2],[28,4]⟩) (.mul (.lit row_3.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[21,3],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.unit))))) (target := row_54.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights54 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_46.three)))) (.mul (.lit ⟨[-14,-2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[21,3],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.three))))) (target := row_54.three) (by decide +kernel) hx))
  · simp only [rowRule,weights54 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_46.five)))) (.mul (.lit ⟨[-14,-2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[21,3],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.five))))) (target := row_54.five) (by decide +kernel) hx))

private theorem weights55 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-1,-1] 2 z vs = value x (⟨[1],[28,4]⟩ : Fraction) * z + value x (⟨[-7,-1],[28,4]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[28,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[28,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1,-1] + ∑ j : Fin 3, factor (x+7) [-1,-1,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat55 (x : ℝ) (hx : 0 ≤ x) : node55 (x+7) = render x row_55 := by
  unfold node55
  rw [flat0 x hx, flat46 x hx, flat3 x hx, flat25 x hx, flat28 x hx]
  apply rowEq
  · simp only [rowRule,weights55 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[14,2],[28,4]⟩) (.mul (.lit row_3.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.unit))))) (target := row_55.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights55 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_46.three)))) (.mul (.lit ⟨[14,2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.three))))) (target := row_55.three) (by decide +kernel) hx))
  · simp only [rowRule,weights55 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_46.five)))) (.mul (.lit ⟨[14,2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.five))))) (target := row_55.five) (by decide +kernel) hx))

private theorem weights56 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-2,-1,-1] 2 z vs = value x (⟨[1],[27,4]⟩ : Fraction) * z + value x (⟨[-7,-1],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-2,-1,-1] + ∑ j : Fin 3, factor (x+7) [-1,-2,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat56 (x : ℝ) (hx : 0 ≤ x) : node56 (x+7) = render x row_56 := by
  unfold node56
  rw [flat0 x hx, flat27 x hx, flat2 x hx, flat25 x hx, flat31 x hx]
  apply rowEq
  · simp only [rowRule,weights56 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[13,2],[27,4]⟩) (.mul (.lit row_2.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_31.unit))))) (target := row_56.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights56 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.three)))) (.mul (.lit ⟨[13,2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_31.three))))) (target := row_56.three) (by decide +kernel) hx))
  · simp only [rowRule,weights56 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.five)))) (.mul (.lit ⟨[13,2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_31.five))))) (target := row_56.five) (by decide +kernel) hx))

theorem flat57 (x : ℝ) (hx : 0 ≤ x) : node57 (x+7) = render x row_57 := by
  exact flat56 x hx

private theorem weights58 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-2,0] 1 z vs = value x (⟨[-1],[28,4]⟩ : Fraction) * z + value x (⟨[7,1],[28,4]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[28,4]⟩ : Fraction) * vs 1 + value x (⟨[-8,-1],[28,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,-2,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,-2,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat58 (x : ℝ) (hx : 0 ≤ x) : node58 (x+7) = render x row_58 := by
  unfold node58
  rw [flat0 x hx, flat33 x hx, flat3 x hx, flat27 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights58 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_33.unit)))) (.mul (.lit ⟨[14,2],[28,4]⟩) (.mul (.lit row_3.unit) (.lit row_3.unit)))) (.mul (.lit ⟨[-8,-1],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_27.unit))))) (target := row_58.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights58 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_33.three)))) (.mul (.lit ⟨[14,2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_27.three))))) (target := row_58.three) (by decide +kernel) hx))
  · simp only [rowRule,weights58 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_33.five)))) (.mul (.lit ⟨[14,2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_27.five))))) (target := row_58.five) (by decide +kernel) hx))

private theorem weights59 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-2,-1,0] 0 z vs = value x (⟨[1],[28,4]⟩ : Fraction) * z + value x (⟨[21,3],[28,4]⟩ : Fraction) * vs 0 + value x (⟨[-15,-2],[28,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[28,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-2,-1,0] + ∑ j : Fin 3, factor (x+7) [-1,-2,-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat59 (x : ℝ) (hx : 0 ≤ x) : node59 (x+7) = render x row_59 := by
  unfold node59
  rw [flat0 x hx, flat28 x hx, flat2 x hx, flat34 x hx, flat31 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights59 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[21,3],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[-15,-2],[28,4]⟩) (.mul (.lit row_2.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[8,1],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_31.unit))))) (target := row_59.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights59 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[21,3],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.three)))) (.mul (.lit ⟨[-15,-2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_31.three))))) (target := row_59.three) (by decide +kernel) hx))
  · simp only [rowRule,weights59 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[21,3],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_28.five)))) (.mul (.lit ⟨[-15,-2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_31.five))))) (target := row_59.five) (by decide +kernel) hx))

private theorem weights60 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-2,-1,-1] 3 z vs = value x (⟨[-1],[27,4]⟩ : Fraction) * z + value x (⟨[7,1],[27,4]⟩ : Fraction) * vs 0 + value x (⟨[-13,-2],[27,4]⟩ : Fraction) * vs 1 + value x (⟨[20,3],[27,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-2,-1,-1] + ∑ j : Fin 3, factor (x+7) [-1,-2,-1,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat60 (x : ℝ) (hx : 0 ≤ x) : node60 (x+7) = render x row_60 := by
  unfold node60
  rw [flat0 x hx, flat27 x hx, flat2 x hx, flat25 x hx, flat31 x hx]
  apply rowEq
  · simp only [rowRule,weights60 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[-13,-2],[27,4]⟩) (.mul (.lit row_2.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_31.unit))))) (target := row_60.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights60 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.three)))) (.mul (.lit ⟨[-13,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_31.three))))) (target := row_60.three) (by decide +kernel) hx))
  · simp only [rowRule,weights60 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[27,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_27.five)))) (.mul (.lit ⟨[-13,-2],[27,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[27,4]⟩) (.mul (.lit row_0.unit) (.lit row_31.five))))) (target := row_60.five) (by decide +kernel) hx))

theorem flat61 (x : ℝ) (hx : 0 ≤ x) : node61 (x+7) = render x row_61 := by
  exact flat60 x hx

theorem flat62 (x : ℝ) (hx : 0 ≤ x) : node62 (x+7) = render x row_62 := by
  norm_num [node62,single,baseThree,baseFive,render,row_62,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> field_simp (disch := positivity) <;> ring

theorem flat63 (x : ℝ) (hx : 0 ≤ x) : node63 (x+7) = render x row_63 := by
  exact flat23 x hx

private theorem weights64 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-2,-2,-2] 3 z vs = value x (⟨[-1],[24,4]⟩ : Fraction) * z + value x (⟨[6,1],[24,4]⟩ : Fraction) * vs 0 + value x (⟨[-12,-2],[24,4]⟩ : Fraction) * vs 1 + value x (⟨[18,3],[24,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-2,-2,-2,-2] + ∑ j : Fin 3, factor (x+7) [-2,-2,-2,-2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat64 (x : ℝ) (hx : 0 ≤ x) : node64 (x+7) = render x row_64 := by
  unfold node64
  rw [flat1 x hx, flat63 x hx, flat19 x hx, flat20 x hx, flat23 x hx]
  apply rowEq
  · simp only [rowRule,weights64 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[24,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[24,4]⟩) (.mul (.lit row_1.unit) (.lit row_63.unit)))) (.mul (.lit ⟨[-12,-2],[24,4]⟩) (.mul (.lit row_19.unit) (.lit row_20.unit)))) (.mul (.lit ⟨[18,3],[24,4]⟩) (.mul (.lit row_1.unit) (.lit row_23.unit))))) (target := row_64.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights64 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[24,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[24,4]⟩) (.mul (.lit row_1.unit) (.lit row_63.three)))) (.mul (.lit ⟨[-12,-2],[24,4]⟩) (.lit qZero))) (.mul (.lit ⟨[18,3],[24,4]⟩) (.mul (.lit row_1.unit) (.lit row_23.three))))) (target := row_64.three) (by decide +kernel) hx))
  · simp only [rowRule,weights64 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[24,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[24,4]⟩) (.mul (.lit row_1.unit) (.lit row_63.five)))) (.mul (.lit ⟨[-12,-2],[24,4]⟩) (.lit qZero))) (.mul (.lit ⟨[18,3],[24,4]⟩) (.mul (.lit row_1.unit) (.lit row_23.five))))) (target := row_64.five) (by decide +kernel) hx))

theorem flat65 (x : ℝ) (hx : 0 ≤ x) : node65 (x+7) = render x row_65 := by
  exact flat64 x hx

private theorem weights66 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-2,-2,-2] 4 z vs = value x (⟨[1],[30,5]⟩ : Fraction) * z + value x (⟨[-6,-1],[30,5]⟩ : Fraction) * vs 0 + value x (⟨[12,2],[30,5]⟩ : Fraction) * vs 1 + value x (⟨[-18,-3],[30,5]⟩ : Fraction) * vs 2 + value x (⟨[24,4],[30,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [-2,-2,-2,-2,-2] + ∑ j : Fin 4, factor (x+7) [-2,-2,-2,-2,-2] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat66 (x : ℝ) (hx : 0 ≤ x) : node66 (x+7) = render x row_66 := by
  unfold node66
  rw [flat62 x hx, flat1 x hx, flat65 x hx, flat19 x hx, flat63 x hx, flat23 x hx, flat20 x hx, flat64 x hx]
  apply rowEq
  · simp only [rowRule,weights66 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[30,5]⟩) (.lit row_62.unit)) (.mul (.lit ⟨[-6,-1],[30,5]⟩) (.mul (.lit row_1.unit) (.lit row_65.unit)))) (.mul (.lit ⟨[12,2],[30,5]⟩) (.mul (.lit row_19.unit) (.lit row_63.unit)))) (.mul (.lit ⟨[-18,-3],[30,5]⟩) (.mul (.lit row_20.unit) (.lit row_23.unit)))) (.mul (.lit ⟨[24,4],[30,5]⟩) (.mul (.lit row_1.unit) (.lit row_64.unit))))) (target := row_66.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights66 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[30,5]⟩) (.lit row_62.three)) (.mul (.lit ⟨[-6,-1],[30,5]⟩) (.mul (.lit row_1.unit) (.lit row_65.three)))) (.mul (.lit ⟨[12,2],[30,5]⟩) (.mul (.lit row_19.unit) (.lit row_63.three)))) (.mul (.lit ⟨[-18,-3],[30,5]⟩) (.mul (.lit row_20.unit) (.lit row_23.three)))) (.mul (.lit ⟨[24,4],[30,5]⟩) (.mul (.lit row_1.unit) (.lit row_64.three))))) (target := row_66.three) (by decide +kernel) hx))
  · simp only [rowRule,weights66 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[30,5]⟩) (.lit row_62.five)) (.mul (.lit ⟨[-6,-1],[30,5]⟩) (.mul (.lit row_1.unit) (.lit row_65.five)))) (.mul (.lit ⟨[12,2],[30,5]⟩) (.mul (.lit row_19.unit) (.lit row_63.five)))) (.mul (.lit ⟨[-18,-3],[30,5]⟩) (.mul (.lit row_20.unit) (.lit row_23.five)))) (.mul (.lit ⟨[24,4],[30,5]⟩) (.mul (.lit row_1.unit) (.lit row_64.five))))) (target := row_66.five) (by decide +kernel) hx))

private theorem weights67 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-2,-2,-1] 0 z vs = value x (⟨[1],[25,4]⟩ : Fraction) * z + value x (⟨[19,3],[25,4]⟩ : Fraction) * vs 0 + value x (⟨[-13,-2],[25,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[25,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-2,-2,-1] + ∑ j : Fin 3, factor (x+7) [-2,-2,-2,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat67 (x : ℝ) (hx : 0 ≤ x) : node67 (x+7) = render x row_67 := by
  unfold node67
  rw [flat1 x hx, flat30 x hx, flat19 x hx, flat2 x hx, flat23 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights67 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[19,3],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.unit)))) (.mul (.lit ⟨[-13,-2],[25,4]⟩) (.mul (.lit row_19.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[7,1],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.unit))))) (target := row_67.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights67 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[19,3],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.three)))) (.mul (.lit ⟨[-13,-2],[25,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.three))))) (target := row_67.three) (by decide +kernel) hx))
  · simp only [rowRule,weights67 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[19,3],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.five)))) (.mul (.lit ⟨[-13,-2],[25,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.five))))) (target := row_67.five) (by decide +kernel) hx))

private theorem weights68 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-2,-2,-1] 3 z vs = value x (⟨[-1],[31,5]⟩ : Fraction) * z + value x (⟨[6,1],[31,5]⟩ : Fraction) * vs 0 + value x (⟨[-12,-2],[31,5]⟩ : Fraction) * vs 1 + value x (⟨[18,3],[31,5]⟩ : Fraction) * vs 2 + value x (⟨[7,1],[31,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-2,-2,-2,-2,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-2,-2,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat68 (x : ℝ) (hx : 0 ≤ x) : node68 (x+7) = render x row_68 := by
  unfold node68
  rw [flat66 x hx, flat1 x hx, flat67 x hx, flat19 x hx, flat30 x hx, flat23 x hx, flat2 x hx, flat64 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights68 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[31,5]⟩) (.lit row_66.unit)) (.mul (.lit ⟨[6,1],[31,5]⟩) (.mul (.lit row_1.unit) (.lit row_67.unit)))) (.mul (.lit ⟨[-12,-2],[31,5]⟩) (.mul (.lit row_19.unit) (.lit row_30.unit)))) (.mul (.lit ⟨[18,3],[31,5]⟩) (.mul (.lit row_2.unit) (.lit row_23.unit)))) (.mul (.lit ⟨[7,1],[31,5]⟩) (.mul (.lit row_0.unit) (.lit row_64.unit))))) (target := row_68.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights68 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[31,5]⟩) (.lit row_66.three)) (.mul (.lit ⟨[6,1],[31,5]⟩) (.mul (.lit row_1.unit) (.lit row_67.three)))) (.mul (.lit ⟨[-12,-2],[31,5]⟩) (.mul (.lit row_19.unit) (.lit row_30.three)))) (.mul (.lit ⟨[18,3],[31,5]⟩) (.mul (.lit row_2.unit) (.lit row_23.three)))) (.mul (.lit ⟨[7,1],[31,5]⟩) (.mul (.lit row_0.unit) (.lit row_64.three))))) (target := row_68.three) (by decide +kernel) hx))
  · simp only [rowRule,weights68 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[31,5]⟩) (.lit row_66.five)) (.mul (.lit ⟨[6,1],[31,5]⟩) (.mul (.lit row_1.unit) (.lit row_67.five)))) (.mul (.lit ⟨[-12,-2],[31,5]⟩) (.mul (.lit row_19.unit) (.lit row_30.five)))) (.mul (.lit ⟨[18,3],[31,5]⟩) (.mul (.lit row_2.unit) (.lit row_23.five)))) (.mul (.lit ⟨[7,1],[31,5]⟩) (.mul (.lit row_0.unit) (.lit row_64.five))))) (target := row_68.five) (by decide +kernel) hx))

private theorem weights69 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-2,-2,-1] 2 z vs = value x (⟨[1],[19,3]⟩ : Fraction) * z + value x (⟨[-6,-1],[19,3]⟩ : Fraction) * vs 0 + value x (⟨[12,2],[19,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-2,-1] + ∑ j : Fin 2, factor (x+7) [-2,-2,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat69 (x : ℝ) (hx : 0 ≤ x) : node69 (x+7) = render x row_69 := by
  unfold node69
  rw [flat23 x hx, flat1 x hx, flat2 x hx, flat19 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights69 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[19,3]⟩) (.lit row_23.unit)) (.mul (.lit ⟨[-6,-1],[19,3]⟩) (.mul (.lit row_1.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[12,2],[19,3]⟩) (.mul (.lit row_19.unit) (.lit row_0.unit))))) (target := row_69.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights69 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[19,3]⟩) (.lit row_23.three)) (.mul (.lit ⟨[-6,-1],[19,3]⟩) (.lit qZero))) (.mul (.lit ⟨[12,2],[19,3]⟩) (.lit qZero)))) (target := row_69.three) (by decide +kernel) hx))
  · simp only [rowRule,weights69 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[19,3]⟩) (.lit row_23.five)) (.mul (.lit ⟨[-6,-1],[19,3]⟩) (.lit qZero))) (.mul (.lit ⟨[12,2],[19,3]⟩) (.lit qZero)))) (target := row_69.five) (by decide +kernel) hx))

private theorem weights70 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-2,-1,-1] 0 z vs = value x (⟨[1],[26,4]⟩ : Fraction) * z + value x (⟨[20,3],[26,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[26,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[26,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-2,-1,-1] + ∑ j : Fin 3, factor (x+7) [-2,-2,-1,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat70 (x : ℝ) (hx : 0 ≤ x) : node70 (x+7) = render x row_70 := by
  unfold node70
  rw [flat1 x hx, flat27 x hx, flat19 x hx, flat25 x hx, flat69 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights70 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[20,3],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[-14,-2],[26,4]⟩) (.mul (.lit row_19.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[7,1],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_69.unit))))) (target := row_70.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights70 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[20,3],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_27.three)))) (.mul (.lit ⟨[-14,-2],[26,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_69.three))))) (target := row_70.three) (by decide +kernel) hx))
  · simp only [rowRule,weights70 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[20,3],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_27.five)))) (.mul (.lit ⟨[-14,-2],[26,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_69.five))))) (target := row_70.five) (by decide +kernel) hx))

private theorem weights71 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-2,-2,-1] 3 z vs = value x (⟨[-1],[25,4]⟩ : Fraction) * z + value x (⟨[6,1],[25,4]⟩ : Fraction) * vs 0 + value x (⟨[-12,-2],[25,4]⟩ : Fraction) * vs 1 + value x (⟨[18,3],[25,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-2,-2,-2,-1] + ∑ j : Fin 3, factor (x+7) [-2,-2,-2,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat71 (x : ℝ) (hx : 0 ≤ x) : node71 (x+7) = render x row_71 := by
  unfold node71
  rw [flat1 x hx, flat30 x hx, flat19 x hx, flat2 x hx, flat23 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights71 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.unit)))) (.mul (.lit ⟨[-12,-2],[25,4]⟩) (.mul (.lit row_19.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[18,3],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.unit))))) (target := row_71.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights71 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.three)))) (.mul (.lit ⟨[-12,-2],[25,4]⟩) (.lit qZero))) (.mul (.lit ⟨[18,3],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.three))))) (target := row_71.three) (by decide +kernel) hx))
  · simp only [rowRule,weights71 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.five)))) (.mul (.lit ⟨[-12,-2],[25,4]⟩) (.lit qZero))) (.mul (.lit ⟨[18,3],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.five))))) (target := row_71.five) (by decide +kernel) hx))

private theorem weights72 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-2,-1,-1] 2 z vs = value x (⟨[1],[32,5]⟩ : Fraction) * z + value x (⟨[-6,-1],[32,5]⟩ : Fraction) * vs 0 + value x (⟨[12,2],[32,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[32,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[32,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-2,-2,-1,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-2,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat72 (x : ℝ) (hx : 0 ≤ x) : node72 (x+7) = render x row_72 := by
  unfold node72
  rw [flat68 x hx, flat1 x hx, flat70 x hx, flat19 x hx, flat27 x hx, flat23 x hx, flat25 x hx, flat71 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights72 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[32,5]⟩) (.lit row_68.unit)) (.mul (.lit ⟨[-6,-1],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_70.unit)))) (.mul (.lit ⟨[12,2],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[14,2],[32,5]⟩) (.mul (.lit row_25.unit) (.lit row_23.unit)))) (.mul (.lit ⟨[-7,-1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_71.unit))))) (target := row_72.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights72 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[32,5]⟩) (.lit row_68.three)) (.mul (.lit ⟨[-6,-1],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_70.three)))) (.mul (.lit ⟨[12,2],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_27.three)))) (.mul (.lit ⟨[14,2],[32,5]⟩) (.mul (.lit row_25.unit) (.lit row_23.three)))) (.mul (.lit ⟨[-7,-1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_71.three))))) (target := row_72.three) (by decide +kernel) hx))
  · simp only [rowRule,weights72 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[32,5]⟩) (.lit row_68.five)) (.mul (.lit ⟨[-6,-1],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_70.five)))) (.mul (.lit ⟨[12,2],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_27.five)))) (.mul (.lit ⟨[14,2],[32,5]⟩) (.mul (.lit row_25.unit) (.lit row_23.five)))) (.mul (.lit ⟨[-7,-1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_71.five))))) (target := row_72.five) (by decide +kernel) hx))

private theorem weights73 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-2,-1,-1] 3 z vs = value x (⟨[-1],[26,4]⟩ : Fraction) * z + value x (⟨[6,1],[26,4]⟩ : Fraction) * vs 0 + value x (⟨[-12,-2],[26,4]⟩ : Fraction) * vs 1 + value x (⟨[19,3],[26,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-2,-2,-1,-1] + ∑ j : Fin 3, factor (x+7) [-2,-2,-1,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat73 (x : ℝ) (hx : 0 ≤ x) : node73 (x+7) = render x row_73 := by
  unfold node73
  rw [flat1 x hx, flat27 x hx, flat19 x hx, flat25 x hx, flat69 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights73 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[-12,-2],[26,4]⟩) (.mul (.lit row_19.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[19,3],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_69.unit))))) (target := row_73.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights73 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_27.three)))) (.mul (.lit ⟨[-12,-2],[26,4]⟩) (.lit qZero))) (.mul (.lit ⟨[19,3],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_69.three))))) (target := row_73.three) (by decide +kernel) hx))
  · simp only [rowRule,weights73 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_27.five)))) (.mul (.lit ⟨[-12,-2],[26,4]⟩) (.lit qZero))) (.mul (.lit ⟨[19,3],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_69.five))))) (target := row_73.five) (by decide +kernel) hx))

private theorem weights74 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-1,-1,-1] 1 z vs = value x (⟨[-1],[33,5]⟩ : Fraction) * z + value x (⟨[6,1],[33,5]⟩ : Fraction) * vs 0 + value x (⟨[21,3],[33,5]⟩ : Fraction) * vs 1 + value x (⟨[-14,-2],[33,5]⟩ : Fraction) * vs 2 + value x (⟨[7,1],[33,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-2,-2,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-1,-1,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat74 (x : ℝ) (hx : 0 ≤ x) : node74 (x+7) = render x row_74 := by
  unfold node74
  rw [flat72 x hx, flat1 x hx, flat53 x hx, flat19 x hx, flat46 x hx, flat69 x hx, flat25 x hx, flat73 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights74 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[33,5]⟩) (.lit row_72.unit)) (.mul (.lit ⟨[6,1],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_53.unit)))) (.mul (.lit ⟨[21,3],[33,5]⟩) (.mul (.lit row_19.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[-14,-2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_69.unit)))) (.mul (.lit ⟨[7,1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_73.unit))))) (target := row_74.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights74 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[33,5]⟩) (.lit row_72.three)) (.mul (.lit ⟨[6,1],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_53.three)))) (.mul (.lit ⟨[21,3],[33,5]⟩) (.mul (.lit row_19.unit) (.lit row_46.three)))) (.mul (.lit ⟨[-14,-2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_69.three)))) (.mul (.lit ⟨[7,1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_73.three))))) (target := row_74.three) (by decide +kernel) hx))
  · simp only [rowRule,weights74 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[33,5]⟩) (.lit row_72.five)) (.mul (.lit ⟨[6,1],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_53.five)))) (.mul (.lit ⟨[21,3],[33,5]⟩) (.mul (.lit row_19.unit) (.lit row_46.five)))) (.mul (.lit ⟨[-14,-2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_69.five)))) (.mul (.lit ⟨[7,1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_73.five))))) (target := row_74.five) (by decide +kernel) hx))

theorem flat75 (x : ℝ) (hx : 0 ≤ x) : node75 (x+7) = render x row_75 := by
  exact flat54 x hx

private theorem weights76 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-1,-1,-1,-1] 0 z vs = value x (⟨[1],[34,5]⟩ : Fraction) * z + value x (⟨[28,4],[34,5]⟩ : Fraction) * vs 0 + value x (⟨[-21,-3],[34,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[34,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[34,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-1,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-2,-1,-1,-1,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat76 (x : ℝ) (hx : 0 ≤ x) : node76 (x+7) = render x row_76 := by
  unfold node76
  rw [flat74 x hx, flat1 x hx, flat75 x hx, flat26 x hx, flat46 x hx, flat47 x hx, flat25 x hx, flat48 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights76 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_74.unit)) (.mul (.lit ⟨[28,4],[34,5]⟩) (.mul (.lit row_1.unit) (.lit row_75.unit)))) (.mul (.lit ⟨[-21,-3],[34,5]⟩) (.mul (.lit row_26.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_47.unit)))) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_48.unit))))) (target := row_76.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights76 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_74.three)) (.mul (.lit ⟨[28,4],[34,5]⟩) (.mul (.lit row_1.unit) (.lit row_75.three)))) (.mul (.lit ⟨[-21,-3],[34,5]⟩) (.mul (.lit row_26.unit) (.lit row_46.three)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_47.three)))) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_48.three))))) (target := row_76.three) (by decide +kernel) hx))
  · simp only [rowRule,weights76 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_74.five)) (.mul (.lit ⟨[28,4],[34,5]⟩) (.mul (.lit row_1.unit) (.lit row_75.five)))) (.mul (.lit ⟨[-21,-3],[34,5]⟩) (.mul (.lit row_26.unit) (.lit row_46.five)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_47.five)))) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_48.five))))) (target := row_76.five) (by decide +kernel) hx))

private theorem weights77 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-1,-1] 4 z vs = value x (⟨[1],[35,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[-21,-3],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[28,4],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [-1,-1,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-1,-1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat77 (x : ℝ) (hx : 0 ≤ x) : node77 (x+7) = render x row_77 := by
  unfold node77
  rw [flat76 x hx, flat0 x hx, flat75 x hx, flat3 x hx, flat46 x hx, flat28 x hx, flat25 x hx, flat54 x hx]
  apply rowEq
  · simp only [rowRule,weights77 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_76.unit)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.unit)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[-21,-3],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.unit))))) (target := row_77.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights77 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_76.three)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.three)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.three)))) (.mul (.lit ⟨[-21,-3],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.three)))) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.three))))) (target := row_77.three) (by decide +kernel) hx))
  · simp only [rowRule,weights77 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_76.five)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.five)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.five)))) (.mul (.lit ⟨[-21,-3],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.five)))) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.five))))) (target := row_77.five) (by decide +kernel) hx))

private theorem weights78 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-1,-1] 3 z vs = value x (⟨[-1],[35,5]⟩ : Fraction) * z + value x (⟨[7,1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[21,3],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[7,1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-1,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat78 (x : ℝ) (hx : 0 ≤ x) : node78 (x+7) = render x row_78 := by
  unfold node78
  rw [flat76 x hx, flat0 x hx, flat75 x hx, flat3 x hx, flat46 x hx, flat28 x hx, flat25 x hx, flat54 x hx]
  apply rowEq
  · simp only [rowRule,weights78 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_76.unit)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.unit)))) (.mul (.lit ⟨[-14,-2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.unit))))) (target := row_78.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights78 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_76.three)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.three)))) (.mul (.lit ⟨[-14,-2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.three)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.three)))) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.three))))) (target := row_78.three) (by decide +kernel) hx))
  · simp only [rowRule,weights78 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_76.five)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.five)))) (.mul (.lit ⟨[-14,-2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.five)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.five)))) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.five))))) (target := row_78.five) (by decide +kernel) hx))

private theorem weights79 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-1,-1,-1] 0 z vs = value x (⟨[1],[33,5]⟩ : Fraction) * z + value x (⟨[27,4],[33,5]⟩ : Fraction) * vs 0 + value x (⟨[-21,-3],[33,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[33,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[33,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-2,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-1,-1,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat79 (x : ℝ) (hx : 0 ≤ x) : node79 (x+7) = render x row_79 := by
  unfold node79
  rw [flat72 x hx, flat1 x hx, flat53 x hx, flat19 x hx, flat46 x hx, flat69 x hx, flat25 x hx, flat73 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights79 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_72.unit)) (.mul (.lit ⟨[27,4],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_53.unit)))) (.mul (.lit ⟨[-21,-3],[33,5]⟩) (.mul (.lit row_19.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[14,2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_69.unit)))) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_73.unit))))) (target := row_79.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights79 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_72.three)) (.mul (.lit ⟨[27,4],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_53.three)))) (.mul (.lit ⟨[-21,-3],[33,5]⟩) (.mul (.lit row_19.unit) (.lit row_46.three)))) (.mul (.lit ⟨[14,2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_69.three)))) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_73.three))))) (target := row_79.three) (by decide +kernel) hx))
  · simp only [rowRule,weights79 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_72.five)) (.mul (.lit ⟨[27,4],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_53.five)))) (.mul (.lit ⟨[-21,-3],[33,5]⟩) (.mul (.lit row_19.unit) (.lit row_46.five)))) (.mul (.lit ⟨[14,2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_69.five)))) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_73.five))))) (target := row_79.five) (by decide +kernel) hx))

theorem flat80 (x : ℝ) (hx : 0 ≤ x) : node80 (x+7) = render x row_80 := by
  exact flat79 x hx

private theorem weights81 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-2,-1] 4 z vs = value x (⟨[1],[34,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[34,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[34,5]⟩ : Fraction) * vs 1 + value x (⟨[-21,-3],[34,5]⟩ : Fraction) * vs 2 + value x (⟨[27,4],[34,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [-1,-1,-1,-2,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-2,-1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat81 (x : ℝ) (hx : 0 ≤ x) : node81 (x+7) = render x row_81 := by
  unfold node81
  rw [flat80 x hx, flat0 x hx, flat61 x hx, flat3 x hx, flat51 x hx, flat28 x hx, flat2 x hx, flat53 x hx]
  apply rowEq
  · simp only [rowRule,weights81 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_80.unit)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_61.unit)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_51.unit)))) (.mul (.lit ⟨[-21,-3],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_53.unit))))) (target := row_81.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights81 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_80.three)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_61.three)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_51.three)))) (.mul (.lit ⟨[-21,-3],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_28.three)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_53.three))))) (target := row_81.three) (by decide +kernel) hx))
  · simp only [rowRule,weights81 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_80.five)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_61.five)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_51.five)))) (.mul (.lit ⟨[-21,-3],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_28.five)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_53.five))))) (target := row_81.five) (by decide +kernel) hx))

theorem flat82 (x : ℝ) (hx : 0 ≤ x) : node82 (x+7) = render x row_82 := by
  exact flat59 x hx

private theorem weights83 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-2,0] 2 z vs = value x (⟨[1],[35,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1,-2,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-2,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat83 (x : ℝ) (hx : 0 ≤ x) : node83 (x+7) = render x row_83 := by
  unfold node83
  rw [flat81 x hx, flat0 x hx, flat82 x hx, flat3 x hx, flat33 x hx, flat28 x hx, flat53 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights83 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_81.unit)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_82.unit)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_33.unit)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_53.unit))))) (target := row_83.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights83 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_81.three)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_82.three)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_33.three)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.three)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_53.three))))) (target := row_83.three) (by decide +kernel) hx))
  · simp only [rowRule,weights83 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_81.five)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_82.five)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_33.five)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.five)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_53.five))))) (target := row_83.five) (by decide +kernel) hx))

private theorem weights84 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-1,-1] 2 z vs = value x (⟨[1],[35,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat84 (x : ℝ) (hx : 0 ≤ x) : node84 (x+7) = render x row_84 := by
  unfold node84
  rw [flat76 x hx, flat0 x hx, flat75 x hx, flat3 x hx, flat46 x hx, flat28 x hx, flat25 x hx, flat54 x hx]
  apply rowEq
  · simp only [rowRule,weights84 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_76.unit)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.unit)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.unit))))) (target := row_84.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights84 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_76.three)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.three)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.three)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.three)))) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.three))))) (target := row_84.three) (by decide +kernel) hx))
  · simp only [rowRule,weights84 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_76.five)) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_75.five)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_46.five)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_25.unit) (.lit row_28.five)))) (.mul (.lit ⟨[-7,-1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.five))))) (target := row_84.five) (by decide +kernel) hx))

private theorem weights85 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-2,-1,-1] 1 z vs = value x (⟨[-1],[32,5]⟩ : Fraction) * z + value x (⟨[6,1],[32,5]⟩ : Fraction) * vs 0 + value x (⟨[20,3],[32,5]⟩ : Fraction) * vs 1 + value x (⟨[-14,-2],[32,5]⟩ : Fraction) * vs 2 + value x (⟨[7,1],[32,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-2,-2,-2,-1,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-2,-1,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat85 (x : ℝ) (hx : 0 ≤ x) : node85 (x+7) = render x row_85 := by
  unfold node85
  rw [flat68 x hx, flat1 x hx, flat70 x hx, flat19 x hx, flat27 x hx, flat23 x hx, flat25 x hx, flat71 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights85 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[32,5]⟩) (.lit row_68.unit)) (.mul (.lit ⟨[6,1],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_70.unit)))) (.mul (.lit ⟨[20,3],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[-14,-2],[32,5]⟩) (.mul (.lit row_25.unit) (.lit row_23.unit)))) (.mul (.lit ⟨[7,1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_71.unit))))) (target := row_85.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights85 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[32,5]⟩) (.lit row_68.three)) (.mul (.lit ⟨[6,1],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_70.three)))) (.mul (.lit ⟨[20,3],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_27.three)))) (.mul (.lit ⟨[-14,-2],[32,5]⟩) (.mul (.lit row_25.unit) (.lit row_23.three)))) (.mul (.lit ⟨[7,1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_71.three))))) (target := row_85.three) (by decide +kernel) hx))
  · simp only [rowRule,weights85 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[32,5]⟩) (.lit row_68.five)) (.mul (.lit ⟨[6,1],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_70.five)))) (.mul (.lit ⟨[20,3],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_27.five)))) (.mul (.lit ⟨[-14,-2],[32,5]⟩) (.mul (.lit row_25.unit) (.lit row_23.five)))) (.mul (.lit ⟨[7,1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_71.five))))) (target := row_85.five) (by decide +kernel) hx))

theorem flat86 (x : ℝ) (hx : 0 ≤ x) : node86 (x+7) = render x row_86 := by
  exact flat52 x hx

private theorem weights87 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-1,-2,-1] 3 z vs = value x (⟨[-1],[26,4]⟩ : Fraction) * z + value x (⟨[6,1],[26,4]⟩ : Fraction) * vs 0 + value x (⟨[-13,-2],[26,4]⟩ : Fraction) * vs 1 + value x (⟨[19,3],[26,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-2,-1,-2,-1] + ∑ j : Fin 3, factor (x+7) [-2,-1,-2,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat87 (x : ℝ) (hx : 0 ≤ x) : node87 (x+7) = render x row_87 := by
  unfold node87
  rw [flat1 x hx, flat51 x hx, flat26 x hx, flat2 x hx, flat24 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights87 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_51.unit)))) (.mul (.lit ⟨[-13,-2],[26,4]⟩) (.mul (.lit row_26.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[19,3],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_24.unit))))) (target := row_87.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights87 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_51.three)))) (.mul (.lit ⟨[-13,-2],[26,4]⟩) (.lit qZero))) (.mul (.lit ⟨[19,3],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_24.three))))) (target := row_87.three) (by decide +kernel) hx))
  · simp only [rowRule,weights87 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[26,4]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[26,4]⟩) (.mul (.lit row_1.unit) (.lit row_51.five)))) (.mul (.lit ⟨[-13,-2],[26,4]⟩) (.lit qZero))) (.mul (.lit ⟨[19,3],[26,4]⟩) (.mul (.lit row_0.unit) (.lit row_24.five))))) (target := row_87.five) (by decide +kernel) hx))

private theorem weights88 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-1,-2,-1,-1] 0 z vs = value x (⟨[1],[33,5]⟩ : Fraction) * z + value x (⟨[27,4],[33,5]⟩ : Fraction) * vs 0 + value x (⟨[-20,-3],[33,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[33,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[33,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-1,-2,-1,-1] + ∑ j : Fin 4, factor (x+7) [-2,-1,-2,-1,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat88 (x : ℝ) (hx : 0 ≤ x) : node88 (x+7) = render x row_88 := by
  unfold node88
  rw [flat85 x hx, flat1 x hx, flat86 x hx, flat26 x hx, flat27 x hx, flat24 x hx, flat25 x hx, flat87 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights88 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_85.unit)) (.mul (.lit ⟨[27,4],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_86.unit)))) (.mul (.lit ⟨[-20,-3],[33,5]⟩) (.mul (.lit row_26.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[14,2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_24.unit)))) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_87.unit))))) (target := row_88.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights88 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_85.three)) (.mul (.lit ⟨[27,4],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_86.three)))) (.mul (.lit ⟨[-20,-3],[33,5]⟩) (.mul (.lit row_26.unit) (.lit row_27.three)))) (.mul (.lit ⟨[14,2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_24.three)))) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_87.three))))) (target := row_88.three) (by decide +kernel) hx))
  · simp only [rowRule,weights88 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_85.five)) (.mul (.lit ⟨[27,4],[33,5]⟩) (.mul (.lit row_1.unit) (.lit row_86.five)))) (.mul (.lit ⟨[-20,-3],[33,5]⟩) (.mul (.lit row_26.unit) (.lit row_27.five)))) (.mul (.lit ⟨[14,2],[33,5]⟩) (.mul (.lit row_25.unit) (.lit row_24.five)))) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_87.five))))) (target := row_88.five) (by decide +kernel) hx))

private theorem weights89 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-2,-1,-1] 4 z vs = value x (⟨[1],[34,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[34,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[34,5]⟩ : Fraction) * vs 1 + value x (⟨[-20,-3],[34,5]⟩ : Fraction) * vs 2 + value x (⟨[27,4],[34,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [-1,-1,-2,-1,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-2,-1,-1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat89 (x : ℝ) (hx : 0 ≤ x) : node89 (x+7) = render x row_89 := by
  unfold node89
  rw [flat88 x hx, flat0 x hx, flat86 x hx, flat3 x hx, flat27 x hx, flat25 x hx, flat52 x hx]
  apply rowEq
  · simp only [rowRule,weights89 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_88.unit)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_86.unit)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[-20,-3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.unit))))) (target := row_89.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights89 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_88.three)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_86.three)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_27.three)))) (.mul (.lit ⟨[-20,-3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_27.three)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.three))))) (target := row_89.three) (by decide +kernel) hx))
  · simp only [rowRule,weights89 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_88.five)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_86.five)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_27.five)))) (.mul (.lit ⟨[-20,-3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_27.five)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.five))))) (target := row_89.five) (by decide +kernel) hx))

end A181199.CertifiedPathOracle
