import CheckedNodesC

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

private theorem weights145 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,0,0] 1 z vs = value x (⟨[-1],[37,5]⟩ : Fraction) * z + value x (⟨[7,1],[37,5]⟩ : Fraction) * vs 0 + value x (⟨[23,3],[37,5]⟩ : Fraction) * vs 1 + value x (⟨[-16,-2],[37,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[37,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,-1,0,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,0,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat145 (x : ℝ) (hx : 0 ≤ x) : node145 (x+7) = render x row_145 := by
  unfold node145
  rw [flat128 x hx, flat0 x hx, flat130 x hx, flat3 x hx, flat39 x hx, flat28 x hx, flat37 x hx, flat131 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights145 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[37,5]⟩) (.lit row_128.unit)) (.mul (.lit ⟨[7,1],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_130.unit)))) (.mul (.lit ⟨[23,3],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[-16,-2],[37,5]⟩) (.mul (.lit row_37.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[8,1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_131.unit))))) (target := row_145.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights145 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[37,5]⟩) (.lit row_128.three)) (.mul (.lit ⟨[7,1],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_130.three)))) (.mul (.lit ⟨[23,3],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_39.three)))) (.mul (.lit ⟨[-16,-2],[37,5]⟩) (.mul (.lit row_37.unit) (.lit row_28.three)))) (.mul (.lit ⟨[8,1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_131.three))))) (target := row_145.three) (by decide +kernel) hx))
  · simp only [rowRule,weights145 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[37,5]⟩) (.lit row_128.five)) (.mul (.lit ⟨[7,1],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_130.five)))) (.mul (.lit ⟨[23,3],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_39.five)))) (.mul (.lit ⟨[-16,-2],[37,5]⟩) (.mul (.lit row_37.unit) (.lit row_28.five)))) (.mul (.lit ⟨[8,1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_131.five))))) (target := row_145.five) (by decide +kernel) hx))

theorem flat146 (x : ℝ) (hx : 0 ≤ x) : node146 (x+7) = render x row_146 := by
  exact flat116 x hx

private theorem weights147 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,0,-1,0] 3 z vs = value x (⟨[-1],[30,4]⟩ : Fraction) * z + value x (⟨[7,1],[30,4]⟩ : Fraction) * vs 0 + value x (⟨[-15,-2],[30,4]⟩ : Fraction) * vs 1 + value x (⟨[22,3],[30,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,0,-1,0] + ∑ j : Fin 3, factor (x+7) [-1,0,-1,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat147 (x : ℝ) (hx : 0 ≤ x) : node147 (x+7) = render x row_147 := by
  unfold node147
  rw [flat0 x hx, flat115 x hx, flat38 x hx, flat34 x hx, flat36 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights147 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_115.unit)))) (.mul (.lit ⟨[-15,-2],[30,4]⟩) (.mul (.lit row_38.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[22,3],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_36.unit))))) (target := row_147.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights147 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_115.three)))) (.mul (.lit ⟨[-15,-2],[30,4]⟩) (.lit qZero))) (.mul (.lit ⟨[22,3],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_36.three))))) (target := row_147.three) (by decide +kernel) hx))
  · simp only [rowRule,weights147 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_115.five)))) (.mul (.lit ⟨[-15,-2],[30,4]⟩) (.lit qZero))) (.mul (.lit ⟨[22,3],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_36.five))))) (target := row_147.five) (by decide +kernel) hx))

private theorem weights148 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,0,-1,0,0] 0 z vs = value x (⟨[1],[38,5]⟩ : Fraction) * z + value x (⟨[31,4],[38,5]⟩ : Fraction) * vs 0 + value x (⟨[-23,-3],[38,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[38,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[38,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,0,-1,0,0] + ∑ j : Fin 4, factor (x+7) [-1,0,-1,0,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat148 (x : ℝ) (hx : 0 ≤ x) : node148 (x+7) = render x row_148 := by
  unfold node148
  rw [flat145 x hx, flat0 x hx, flat146 x hx, flat38 x hx, flat39 x hx, flat36 x hx, flat37 x hx, flat147 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights148 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_145.unit)) (.mul (.lit ⟨[31,4],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_146.unit)))) (.mul (.lit ⟨[-23,-3],[38,5]⟩) (.mul (.lit row_38.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[16,2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_36.unit)))) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_147.unit))))) (target := row_148.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights148 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_145.three)) (.mul (.lit ⟨[31,4],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_146.three)))) (.mul (.lit ⟨[-23,-3],[38,5]⟩) (.mul (.lit row_38.unit) (.lit row_39.three)))) (.mul (.lit ⟨[16,2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_36.three)))) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_147.three))))) (target := row_148.three) (by decide +kernel) hx))
  · simp only [rowRule,weights148 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_145.five)) (.mul (.lit ⟨[31,4],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_146.five)))) (.mul (.lit ⟨[-23,-3],[38,5]⟩) (.mul (.lit row_38.unit) (.lit row_39.five)))) (.mul (.lit ⟨[16,2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_36.five)))) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_147.five))))) (target := row_148.five) (by decide +kernel) hx))

private theorem weights149 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,-1,0,0] 4 z vs = value x (⟨[1],[39,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[39,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[39,5]⟩ : Fraction) * vs 1 + value x (⟨[-23,-3],[39,5]⟩ : Fraction) * vs 2 + value x (⟨[31,4],[39,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [0,0,-1,0,0] + ∑ j : Fin 4, factor (x+7) [0,0,-1,0,0] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat149 (x : ℝ) (hx : 0 ≤ x) : node149 (x+7) = render x row_149 := by
  unfold node149
  rw [flat148 x hx, flat32 x hx, flat146 x hx, flat35 x hx, flat39 x hx, flat37 x hx, flat116 x hx]
  apply rowEq
  · simp only [rowRule,weights149 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_148.unit)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_146.unit)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[-23,-3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.unit))))) (target := row_149.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights149 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_148.three)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_146.three)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_39.three)))) (.mul (.lit ⟨[-23,-3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_39.three)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.three))))) (target := row_149.three) (by decide +kernel) hx))
  · simp only [rowRule,weights149 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_148.five)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_146.five)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_39.five)))) (.mul (.lit ⟨[-23,-3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_39.five)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.five))))) (target := row_149.five) (by decide +kernel) hx))

private theorem weights150 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,-1,0,1] 1 z vs = value x (⟨[-1],[40,5]⟩ : Fraction) * z + value x (⟨[8,1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[24,3],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[-17,-2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,-1,0,1] + ∑ j : Fin 4, factor (x+7) [0,0,-1,0,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat150 (x : ℝ) (hx : 0 ≤ x) : node150 (x+7) = render x row_150 := by
  unfold node150
  rw [flat149 x hx, flat32 x hx, flat124 x hx, flat35 x hx, flat40 x hx, flat39 x hx, flat123 x hx, flat116 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights150 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_149.unit)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_124.unit)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[-17,-2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[9,1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_116.unit))))) (target := row_150.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights150 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_149.three)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_124.three)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.three)))) (.mul (.lit ⟨[-17,-2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_39.three)))) (.mul (.lit ⟨[9,1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_116.three))))) (target := row_150.three) (by decide +kernel) hx))
  · simp only [rowRule,weights150 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_149.five)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_124.five)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.five)))) (.mul (.lit ⟨[-17,-2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_39.five)))) (.mul (.lit ⟨[9,1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_116.five))))) (target := row_150.five) (by decide +kernel) hx))

private theorem weights151 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,-1,0,0] 3 z vs = value x (⟨[-1],[39,5]⟩ : Fraction) * z + value x (⟨[8,1],[39,5]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[39,5]⟩ : Fraction) * vs 1 + value x (⟨[23,3],[39,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[39,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,-1,0,0] + ∑ j : Fin 4, factor (x+7) [0,0,-1,0,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat151 (x : ℝ) (hx : 0 ≤ x) : node151 (x+7) = render x row_151 := by
  unfold node151
  rw [flat148 x hx, flat32 x hx, flat146 x hx, flat35 x hx, flat39 x hx, flat37 x hx, flat116 x hx]
  apply rowEq
  · simp only [rowRule,weights151 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[39,5]⟩) (.lit row_148.unit)) (.mul (.lit ⟨[8,1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_146.unit)))) (.mul (.lit ⟨[-16,-2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[23,3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[8,1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.unit))))) (target := row_151.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights151 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[39,5]⟩) (.lit row_148.three)) (.mul (.lit ⟨[8,1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_146.three)))) (.mul (.lit ⟨[-16,-2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_39.three)))) (.mul (.lit ⟨[23,3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_39.three)))) (.mul (.lit ⟨[8,1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.three))))) (target := row_151.three) (by decide +kernel) hx))
  · simp only [rowRule,weights151 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[39,5]⟩) (.lit row_148.five)) (.mul (.lit ⟨[8,1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_146.five)))) (.mul (.lit ⟨[-16,-2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_39.five)))) (.mul (.lit ⟨[23,3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_39.five)))) (.mul (.lit ⟨[8,1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.five))))) (target := row_151.five) (by decide +kernel) hx))

theorem flat152 (x : ℝ) (hx : 0 ≤ x) : node152 (x+7) = render x row_152 := by
  exact flat122 x hx

private theorem weights153 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [0,1] 1 z vs = value x (⟨[-1],[17,2]⟩ : Fraction) * z + value x (⟨[8,1],[17,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,1] + ∑ j : Fin 1, factor (x+7) [0,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat153 (x : ℝ) (hx : 0 ≤ x) : node153 (x+7) = value x row_153.unit := by
  unfold node153
  rw [flat32 x hx, flat44 x hx]
  simp only [rowRule,weights153 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[17,2]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[17,2]⟩) (.mul (.lit row_32.unit) (.lit row_44.unit))))) (target := row_153.unit) (by decide +kernel) hx))

theorem flat154 (x : ℝ) (hx : 0 ≤ x) : node154 (x+7) = value x row_154.unit := by
  exact flat153 x hx

private theorem weights155 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,-1,1] 3 z vs = value x (⟨[-1],[32,4]⟩ : Fraction) * z + value x (⟨[8,1],[32,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[32,4]⟩ : Fraction) * vs 1 + value x (⟨[23,3],[32,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,-1,1] + ∑ j : Fin 3, factor (x+7) [0,0,-1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat155 (x : ℝ) (hx : 0 ≤ x) : node155 (x+7) = render x row_155 := by
  unfold node155
  rw [flat32 x hx, flat45 x hx, flat35 x hx, flat39 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights155 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_45.unit)))) (.mul (.lit ⟨[-16,-2],[32,4]⟩) (.mul (.lit row_35.unit) (.lit row_35.unit)))) (.mul (.lit ⟨[23,3],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_39.unit))))) (target := row_155.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights155 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_45.three)))) (.mul (.lit ⟨[-16,-2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_39.three))))) (target := row_155.three) (by decide +kernel) hx))
  · simp only [rowRule,weights155 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_45.five)))) (.mul (.lit ⟨[-16,-2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_39.five))))) (target := row_155.five) (by decide +kernel) hx))

private theorem weights156 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,-1,1,0] 1 z vs = value x (⟨[-1],[40,5]⟩ : Fraction) * z + value x (⟨[8,1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[24,3],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[-17,-2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,-1,1,0] + ∑ j : Fin 4, factor (x+7) [0,0,-1,1,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat156 (x : ℝ) (hx : 0 ≤ x) : node156 (x+7) = render x row_156 := by
  unfold node156
  rw [flat151 x hx, flat32 x hx, flat152 x hx, flat35 x hx, flat41 x hx, flat39 x hx, flat154 x hx, flat155 x hx]
  apply rowEq
  · simp only [rowRule,weights156 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_151.unit)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_152.unit)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_41.unit)))) (.mul (.lit ⟨[-17,-2],[40,5]⟩) (.mul (.lit row_154.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_155.unit))))) (target := row_156.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights156 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_151.three)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_152.three)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_41.three)))) (.mul (.lit ⟨[-17,-2],[40,5]⟩) (.mul (.lit row_154.unit) (.lit row_39.three)))) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_155.three))))) (target := row_156.three) (by decide +kernel) hx))
  · simp only [rowRule,weights156 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_151.five)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_152.five)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_41.five)))) (.mul (.lit ⟨[-17,-2],[40,5]⟩) (.mul (.lit row_154.unit) (.lit row_39.five)))) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_155.five))))) (target := row_156.five) (by decide +kernel) hx))

private theorem weights157 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,-1,1] 1 z vs = value x (⟨[-1],[40,5]⟩ : Fraction) * z + value x (⟨[8,1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[24,3],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[-16,-2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,0,-1,1] + ∑ j : Fin 4, factor (x+7) [0,0,0,-1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat157 (x : ℝ) (hx : 0 ≤ x) : node157 (x+7) = render x row_157 := by
  unfold node157
  rw [flat141 x hx, flat32 x hx, flat142 x hx, flat35 x hx, flat45 x hx, flat40 x hx, flat117 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights157 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_141.unit)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_142.unit)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_45.unit)))) (.mul (.lit ⟨[-16,-2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[9,1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_117.unit))))) (target := row_157.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights157 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_141.three)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_142.three)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_45.three)))) (.mul (.lit ⟨[-16,-2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.three)))) (.mul (.lit ⟨[9,1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_117.three))))) (target := row_157.three) (by decide +kernel) hx))
  · simp only [rowRule,weights157 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_141.five)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_142.five)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_45.five)))) (.mul (.lit ⟨[-16,-2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.five)))) (.mul (.lit ⟨[9,1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_117.five))))) (target := row_157.five) (by decide +kernel) hx))

private theorem weights158 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,-1,0,0,0] 4 z vs = value x (⟨[1],[39,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[39,5]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[39,5]⟩ : Fraction) * vs 1 + value x (⟨[-23,-3],[39,5]⟩ : Fraction) * vs 2 + value x (⟨[31,4],[39,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [0,-1,0,0,0] + ∑ j : Fin 4, factor (x+7) [0,-1,0,0,0] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat158 (x : ℝ) (hx : 0 ≤ x) : node158 (x+7) = render x row_158 := by
  unfold node158
  rw [flat139 x hx, flat32 x hx, flat117 x hx, flat34 x hx, flat110 x hx, flat43 x hx, flat37 x hx, flat125 x hx]
  apply rowEq
  · simp only [rowRule,weights158 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_139.unit)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_117.unit)))) (.mul (.lit ⟨[15,2],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[-23,-3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_43.unit)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_125.unit))))) (target := row_158.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights158 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_139.three)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_117.three)))) (.mul (.lit ⟨[15,2],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_110.three)))) (.mul (.lit ⟨[-23,-3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_43.three)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_125.three))))) (target := row_158.three) (by decide +kernel) hx))
  · simp only [rowRule,weights158 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_139.five)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_117.five)))) (.mul (.lit ⟨[15,2],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_110.five)))) (.mul (.lit ⟨[-23,-3],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_43.five)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_125.five))))) (target := row_158.five) (by decide +kernel) hx))

private theorem weights159 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,0,1] 0 z vs = value x (⟨[1],[25,3]⟩ : Fraction) * z + value x (⟨[17,2],[25,3]⟩ : Fraction) * vs 0 + value x (⟨[-9,-1],[25,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,0,1] + ∑ j : Fin 2, factor (x+7) [0,0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat159 (x : ℝ) (hx : 0 ≤ x) : node159 (x+7) = render x row_159 := by
  unfold node159
  rw [flat40 x hx, flat32 x hx, flat123 x hx, flat35 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights159 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_40.unit)) (.mul (.lit ⟨[17,2],[25,3]⟩) (.mul (.lit row_32.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[-9,-1],[25,3]⟩) (.mul (.lit row_35.unit) (.lit row_44.unit))))) (target := row_159.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights159 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_40.three)) (.mul (.lit ⟨[17,2],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[25,3]⟩) (.lit qZero)))) (target := row_159.three) (by decide +kernel) hx))
  · simp only [rowRule,weights159 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_40.five)) (.mul (.lit ⟨[17,2],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[25,3]⟩) (.lit qZero)))) (target := row_159.five) (by decide +kernel) hx))

private theorem weights160 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,-1,0,0,1] 0 z vs = value x (⟨[1],[40,5]⟩ : Fraction) * z + value x (⟨[32,4],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[-25,-3],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[17,2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,-1,0,0,1] + ∑ j : Fin 4, factor (x+7) [0,-1,0,0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat160 (x : ℝ) (hx : 0 ≤ x) : node160 (x+7) = render x row_160 := by
  unfold node160
  rw [flat158 x hx, flat32 x hx, flat118 x hx, flat34 x hx, flat159 x hx, flat43 x hx, flat123 x hx, flat125 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights160 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_158.unit)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.unit)))) (.mul (.lit ⟨[-25,-3],[40,5]⟩) (.mul (.lit row_34.unit) (.lit row_159.unit)))) (.mul (.lit ⟨[17,2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_43.unit)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_125.unit))))) (target := row_160.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights160 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_158.three)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.three)))) (.mul (.lit ⟨[-25,-3],[40,5]⟩) (.mul (.lit row_34.unit) (.lit row_159.three)))) (.mul (.lit ⟨[17,2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_43.three)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_125.three))))) (target := row_160.three) (by decide +kernel) hx))
  · simp only [rowRule,weights160 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_158.five)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.five)))) (.mul (.lit ⟨[-25,-3],[40,5]⟩) (.mul (.lit row_34.unit) (.lit row_159.five)))) (.mul (.lit ⟨[17,2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_43.five)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_125.five))))) (target := row_160.five) (by decide +kernel) hx))

private theorem weights161 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-1,0] 2 z vs = value x (⟨[1],[36,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[36,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[36,5]⟩ : Fraction) * vs 1 + value x (⟨[15,2],[36,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[36,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1,-1,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-1,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat161 (x : ℝ) (hx : 0 ≤ x) : node161 (x+7) = render x row_161 := by
  unfold node161
  rw [flat77 x hx, flat0 x hx, flat127 x hx, flat3 x hx, flat42 x hx, flat28 x hx, flat34 x hx, flat54 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights161 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[36,5]⟩) (.lit row_77.unit)) (.mul (.lit ⟨[-7,-1],[36,5]⟩) (.mul (.lit row_0.unit) (.lit row_127.unit)))) (.mul (.lit ⟨[14,2],[36,5]⟩) (.mul (.lit row_3.unit) (.lit row_42.unit)))) (.mul (.lit ⟨[15,2],[36,5]⟩) (.mul (.lit row_34.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[-8,-1],[36,5]⟩) (.mul (.lit row_32.unit) (.lit row_54.unit))))) (target := row_161.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights161 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[36,5]⟩) (.lit row_77.three)) (.mul (.lit ⟨[-7,-1],[36,5]⟩) (.mul (.lit row_0.unit) (.lit row_127.three)))) (.mul (.lit ⟨[14,2],[36,5]⟩) (.mul (.lit row_3.unit) (.lit row_42.three)))) (.mul (.lit ⟨[15,2],[36,5]⟩) (.mul (.lit row_34.unit) (.lit row_28.three)))) (.mul (.lit ⟨[-8,-1],[36,5]⟩) (.mul (.lit row_32.unit) (.lit row_54.three))))) (target := row_161.three) (by decide +kernel) hx))
  · simp only [rowRule,weights161 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[36,5]⟩) (.lit row_77.five)) (.mul (.lit ⟨[-7,-1],[36,5]⟩) (.mul (.lit row_0.unit) (.lit row_127.five)))) (.mul (.lit ⟨[14,2],[36,5]⟩) (.mul (.lit row_3.unit) (.lit row_42.five)))) (.mul (.lit ⟨[15,2],[36,5]⟩) (.mul (.lit row_34.unit) (.lit row_28.five)))) (.mul (.lit ⟨[-8,-1],[36,5]⟩) (.mul (.lit row_32.unit) (.lit row_54.five))))) (target := row_161.five) (by decide +kernel) hx))

theorem flat162 (x : ℝ) (hx : 0 ≤ x) : node162 (x+7) = render x row_162 := by
  exact flat130 x hx

private theorem weights163 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-1,0] 2 z vs = value x (⟨[1],[29,4]⟩ : Fraction) * z + value x (⟨[-7,-1],[29,4]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[29,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[29,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,-1,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat163 (x : ℝ) (hx : 0 ≤ x) : node163 (x+7) = render x row_163 := by
  unfold node163
  rw [flat0 x hx, flat42 x hx, flat3 x hx, flat34 x hx, flat28 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights163 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.unit)))) (.mul (.lit ⟨[14,2],[29,4]⟩) (.mul (.lit row_3.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[8,1],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.unit))))) (target := row_163.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights163 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.three)))) (.mul (.lit ⟨[14,2],[29,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.three))))) (target := row_163.three) (by decide +kernel) hx))
  · simp only [rowRule,weights163 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.five)))) (.mul (.lit ⟨[14,2],[29,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.five))))) (target := row_163.five) (by decide +kernel) hx))

private theorem weights164 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,0,-1,0] 0 z vs = value x (⟨[1],[37,5]⟩ : Fraction) * z + value x (⟨[30,4],[37,5]⟩ : Fraction) * vs 0 + value x (⟨[-23,-3],[37,5]⟩ : Fraction) * vs 1 + value x (⟨[15,2],[37,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[37,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-1,0,-1,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,0,-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat164 (x : ℝ) (hx : 0 ≤ x) : node164 (x+7) = render x row_164 := by
  unfold node164
  rw [flat161 x hx, flat0 x hx, flat162 x hx, flat3 x hx, flat115 x hx, flat129 x hx, flat34 x hx, flat163 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights164 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[37,5]⟩) (.lit row_161.unit)) (.mul (.lit ⟨[30,4],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_162.unit)))) (.mul (.lit ⟨[-23,-3],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_115.unit)))) (.mul (.lit ⟨[15,2],[37,5]⟩) (.mul (.lit row_34.unit) (.lit row_129.unit)))) (.mul (.lit ⟨[-8,-1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_163.unit))))) (target := row_164.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights164 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[37,5]⟩) (.lit row_161.three)) (.mul (.lit ⟨[30,4],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_162.three)))) (.mul (.lit ⟨[-23,-3],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_115.three)))) (.mul (.lit ⟨[15,2],[37,5]⟩) (.mul (.lit row_34.unit) (.lit row_129.three)))) (.mul (.lit ⟨[-8,-1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_163.three))))) (target := row_164.three) (by decide +kernel) hx))
  · simp only [rowRule,weights164 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[37,5]⟩) (.lit row_161.five)) (.mul (.lit ⟨[30,4],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_162.five)))) (.mul (.lit ⟨[-23,-3],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_115.five)))) (.mul (.lit ⟨[15,2],[37,5]⟩) (.mul (.lit row_34.unit) (.lit row_129.five)))) (.mul (.lit ⟨[-8,-1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_163.five))))) (target := row_164.five) (by decide +kernel) hx))

private theorem weights165 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,-1,0,-1,0] 4 z vs = value x (⟨[1],[38,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[38,5]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[38,5]⟩ : Fraction) * vs 1 + value x (⟨[-23,-3],[38,5]⟩ : Fraction) * vs 2 + value x (⟨[30,4],[38,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [0,-1,0,-1,0] + ∑ j : Fin 4, factor (x+7) [0,-1,0,-1,0] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat165 (x : ℝ) (hx : 0 ≤ x) : node165 (x+7) = render x row_165 := by
  unfold node165
  rw [flat164 x hx, flat32 x hx, flat162 x hx, flat34 x hx, flat115 x hx, flat43 x hx, flat130 x hx]
  apply rowEq
  · simp only [rowRule,weights165 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_164.unit)) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_162.unit)))) (.mul (.lit ⟨[15,2],[38,5]⟩) (.mul (.lit row_34.unit) (.lit row_115.unit)))) (.mul (.lit ⟨[-23,-3],[38,5]⟩) (.mul (.lit row_34.unit) (.lit row_43.unit)))) (.mul (.lit ⟨[30,4],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_130.unit))))) (target := row_165.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights165 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_164.three)) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_162.three)))) (.mul (.lit ⟨[15,2],[38,5]⟩) (.mul (.lit row_34.unit) (.lit row_115.three)))) (.mul (.lit ⟨[-23,-3],[38,5]⟩) (.mul (.lit row_34.unit) (.lit row_43.three)))) (.mul (.lit ⟨[30,4],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_130.three))))) (target := row_165.three) (by decide +kernel) hx))
  · simp only [rowRule,weights165 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_164.five)) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_162.five)))) (.mul (.lit ⟨[15,2],[38,5]⟩) (.mul (.lit row_34.unit) (.lit row_115.five)))) (.mul (.lit ⟨[-23,-3],[38,5]⟩) (.mul (.lit row_34.unit) (.lit row_43.five)))) (.mul (.lit ⟨[30,4],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_130.five))))) (target := row_165.five) (by decide +kernel) hx))

private theorem weights166 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,-1,0,-1,1] 2 z vs = value x (⟨[1],[39,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[39,5]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[39,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[39,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[39,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,-1,0,-1,1] + ∑ j : Fin 4, factor (x+7) [0,-1,0,-1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat166 (x : ℝ) (hx : 0 ≤ x) : node166 (x+7) = render x row_166 := by
  unfold node166
  rw [flat165 x hx, flat32 x hx, flat116 x hx, flat34 x hx, flat45 x hx, flat43 x hx, flat35 x hx, flat130 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights166 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_165.unit)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.unit)))) (.mul (.lit ⟨[15,2],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_45.unit)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_43.unit)))) (.mul (.lit ⟨[-9,-1],[39,5]⟩) (.mul (.lit row_44.unit) (.lit row_130.unit))))) (target := row_166.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights166 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_165.three)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.three)))) (.mul (.lit ⟨[15,2],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_45.three)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_43.three)))) (.mul (.lit ⟨[-9,-1],[39,5]⟩) (.mul (.lit row_44.unit) (.lit row_130.three))))) (target := row_166.three) (by decide +kernel) hx))
  · simp only [rowRule,weights166 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_165.five)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_116.five)))) (.mul (.lit ⟨[15,2],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_45.five)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_43.five)))) (.mul (.lit ⟨[-9,-1],[39,5]⟩) (.mul (.lit row_44.unit) (.lit row_130.five))))) (target := row_166.five) (by decide +kernel) hx))

private theorem weights167 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,-1,1] 2 z vs = value x (⟨[1],[25,3]⟩ : Fraction) * z + value x (⟨[-9,-1],[25,3]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[25,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,-1,1] + ∑ j : Fin 2, factor (x+7) [1,-1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat167 (x : ℝ) (hx : 0 ≤ x) : node167 (x+7) = render x row_167 := by
  unfold node167
  rw [flat45 x hx, flat44 x hx, flat35 x hx, flat37 x hx]
  apply rowEq
  · simp only [rowRule,weights167 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_45.unit)) (.mul (.lit ⟨[-9,-1],[25,3]⟩) (.mul (.lit row_44.unit) (.lit row_35.unit)))) (.mul (.lit ⟨[16,2],[25,3]⟩) (.mul (.lit row_37.unit) (.lit row_44.unit))))) (target := row_167.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights167 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_45.three)) (.mul (.lit ⟨[-9,-1],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[16,2],[25,3]⟩) (.lit qZero)))) (target := row_167.three) (by decide +kernel) hx))
  · simp only [rowRule,weights167 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_45.five)) (.mul (.lit ⟨[-9,-1],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[16,2],[25,3]⟩) (.lit qZero)))) (target := row_167.five) (by decide +kernel) hx))

theorem flat168 (x : ℝ) (hx : 0 ≤ x) : node168 (x+7) = render x row_168 := by
  exact flat167 x hx

private theorem weights169 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,-1,1] 2 z vs = value x (⟨[1],[24,3]⟩ : Fraction) * z + value x (⟨[-8,-1],[24,3]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[24,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,-1,1] + ∑ j : Fin 2, factor (x+7) [0,-1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat169 (x : ℝ) (hx : 0 ≤ x) : node169 (x+7) = render x row_169 := by
  unfold node169
  rw [flat43 x hx, flat32 x hx, flat35 x hx, flat34 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights169 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_43.unit)) (.mul (.lit ⟨[-8,-1],[24,3]⟩) (.mul (.lit row_32.unit) (.lit row_35.unit)))) (.mul (.lit ⟨[15,2],[24,3]⟩) (.mul (.lit row_34.unit) (.lit row_44.unit))))) (target := row_169.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights169 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_43.three)) (.mul (.lit ⟨[-8,-1],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[15,2],[24,3]⟩) (.lit qZero)))) (target := row_169.three) (by decide +kernel) hx))
  · simp only [rowRule,weights169 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[24,3]⟩) (.lit row_43.five)) (.mul (.lit ⟨[-8,-1],[24,3]⟩) (.lit qZero))) (.mul (.lit ⟨[15,2],[24,3]⟩) (.lit qZero)))) (target := row_169.five) (by decide +kernel) hx))

private theorem weights170 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,-1,1,-1,1] 0 z vs = value x (⟨[1],[40,5]⟩ : Fraction) * z + value x (⟨[32,4],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[-25,-3],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,-1,1,-1,1] + ∑ j : Fin 4, factor (x+7) [0,-1,1,-1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat170 (x : ℝ) (hx : 0 ≤ x) : node170 (x+7) = render x row_170 := by
  unfold node170
  rw [flat166 x hx, flat32 x hx, flat122 x hx, flat34 x hx, flat168 x hx, flat169 x hx, flat35 x hx, flat120 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights170 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_166.unit)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_122.unit)))) (.mul (.lit ⟨[-25,-3],[40,5]⟩) (.mul (.lit row_34.unit) (.lit row_168.unit)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_169.unit)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_120.unit))))) (target := row_170.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights170 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_166.three)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_122.three)))) (.mul (.lit ⟨[-25,-3],[40,5]⟩) (.mul (.lit row_34.unit) (.lit row_168.three)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_169.three)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_120.three))))) (target := row_170.three) (by decide +kernel) hx))
  · simp only [rowRule,weights170 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_166.five)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_122.five)))) (.mul (.lit ⟨[-25,-3],[40,5]⟩) (.mul (.lit row_34.unit) (.lit row_168.five)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_169.five)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_120.five))))) (target := row_170.five) (by decide +kernel) hx))

private theorem weights171 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,-1,0,1] 0 z vs = value x (⟨[1],[40,5]⟩ : Fraction) * z + value x (⟨[32,4],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[-24,-3],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[17,2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,0,-1,0,1] + ∑ j : Fin 4, factor (x+7) [0,0,-1,0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat171 (x : ℝ) (hx : 0 ≤ x) : node171 (x+7) = render x row_171 := by
  unfold node171
  rw [flat149 x hx, flat32 x hx, flat124 x hx, flat35 x hx, flat40 x hx, flat39 x hx, flat123 x hx, flat116 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights171 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_149.unit)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_124.unit)))) (.mul (.lit ⟨[-24,-3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[17,2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_116.unit))))) (target := row_171.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights171 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_149.three)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_124.three)))) (.mul (.lit ⟨[-24,-3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.three)))) (.mul (.lit ⟨[17,2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_39.three)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_116.three))))) (target := row_171.three) (by decide +kernel) hx))
  · simp only [rowRule,weights171 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_149.five)) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_124.five)))) (.mul (.lit ⟨[-24,-3],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.five)))) (.mul (.lit ⟨[17,2],[40,5]⟩) (.mul (.lit row_123.unit) (.lit row_39.five)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_116.five))))) (target := row_171.five) (by decide +kernel) hx))

private theorem weights172 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [1,1] 1 z vs = value x (⟨[-1],[18,2]⟩ : Fraction) * z + value x (⟨[9,1],[18,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1] + ∑ j : Fin 1, factor (x+7) [1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat172 (x : ℝ) (hx : 0 ≤ x) : node172 (x+7) = value x row_172.unit := by
  unfold node172
  rw [flat44 x hx]
  simp only [rowRule,weights172 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[18,2]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[18,2]⟩) (.mul (.lit row_44.unit) (.lit row_44.unit))))) (target := row_172.unit) (by decide +kernel) hx))

private theorem weights173 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,0,1] 1 z vs = value x (⟨[-1],[25,3]⟩ : Fraction) * z + value x (⟨[8,1],[25,3]⟩ : Fraction) * vs 0 + value x (⟨[9,1],[25,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,1] + ∑ j : Fin 2, factor (x+7) [0,0,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat173 (x : ℝ) (hx : 0 ≤ x) : node173 (x+7) = render x row_173 := by
  unfold node173
  rw [flat40 x hx, flat32 x hx, flat123 x hx, flat35 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights173 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[25,3]⟩) (.lit row_40.unit)) (.mul (.lit ⟨[8,1],[25,3]⟩) (.mul (.lit row_32.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[9,1],[25,3]⟩) (.mul (.lit row_35.unit) (.lit row_44.unit))))) (target := row_173.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights173 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[25,3]⟩) (.lit row_40.three)) (.mul (.lit ⟨[8,1],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[25,3]⟩) (.lit qZero)))) (target := row_173.three) (by decide +kernel) hx))
  · simp only [rowRule,weights173 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[25,3]⟩) (.lit row_40.five)) (.mul (.lit ⟨[8,1],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[25,3]⟩) (.lit qZero)))) (target := row_173.five) (by decide +kernel) hx))

theorem flat174 (x : ℝ) (hx : 0 ≤ x) : node174 (x+7) = value x row_174.unit := by
  exact flat172 x hx

private theorem weights175 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,1,1] 0 z vs = value x (⟨[1],[26,3]⟩ : Fraction) * z + value x (⟨[18,2],[26,3]⟩ : Fraction) * vs 0 + value x (⟨[-9,-1],[26,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,1,1] + ∑ j : Fin 2, factor (x+7) [0,1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat175 (x : ℝ) (hx : 0 ≤ x) : node175 (x+7) = render x row_175 := by
  unfold node175
  rw [flat173 x hx, flat32 x hx, flat174 x hx, flat153 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights175 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_173.unit)) (.mul (.lit ⟨[18,2],[26,3]⟩) (.mul (.lit row_32.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[-9,-1],[26,3]⟩) (.mul (.lit row_153.unit) (.lit row_44.unit))))) (target := row_175.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights175 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_173.three)) (.mul (.lit ⟨[18,2],[26,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[26,3]⟩) (.lit qZero)))) (target := row_175.three) (by decide +kernel) hx))
  · simp only [rowRule,weights175 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_173.five)) (.mul (.lit ⟨[18,2],[26,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[26,3]⟩) (.lit qZero)))) (target := row_175.five) (by decide +kernel) hx))

private theorem weights176 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,1,1] 2 z vs = value x (⟨[1],[27,3]⟩ : Fraction) * z + value x (⟨[-9,-1],[27,3]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[27,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1] + ∑ j : Fin 2, factor (x+7) [1,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat176 (x : ℝ) (hx : 0 ≤ x) : node176 (x+7) = render x row_176 := by
  unfold node176
  rw [flat175 x hx, flat44 x hx, flat174 x hx, flat172 x hx]
  apply rowEq
  · simp only [rowRule,weights176 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_175.unit)) (.mul (.lit ⟨[-9,-1],[27,3]⟩) (.mul (.lit row_44.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[18,2],[27,3]⟩) (.mul (.lit row_172.unit) (.lit row_44.unit))))) (target := row_176.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights176 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_175.three)) (.mul (.lit ⟨[-9,-1],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[18,2],[27,3]⟩) (.lit qZero)))) (target := row_176.three) (by decide +kernel) hx))
  · simp only [rowRule,weights176 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_175.five)) (.mul (.lit ⟨[-9,-1],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[18,2],[27,3]⟩) (.lit qZero)))) (target := row_176.five) (by decide +kernel) hx))

private theorem weights177 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,1,1] 1 z vs = value x (⟨[-1],[27,3]⟩ : Fraction) * z + value x (⟨[9,1],[27,3]⟩ : Fraction) * vs 0 + value x (⟨[9,1],[27,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,1] + ∑ j : Fin 2, factor (x+7) [1,1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat177 (x : ℝ) (hx : 0 ≤ x) : node177 (x+7) = render x row_177 := by
  unfold node177
  rw [flat175 x hx, flat44 x hx, flat174 x hx, flat172 x hx]
  apply rowEq
  · simp only [rowRule,weights177 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[27,3]⟩) (.lit row_175.unit)) (.mul (.lit ⟨[9,1],[27,3]⟩) (.mul (.lit row_44.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[9,1],[27,3]⟩) (.mul (.lit row_172.unit) (.lit row_44.unit))))) (target := row_177.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights177 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[27,3]⟩) (.lit row_175.three)) (.mul (.lit ⟨[9,1],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[27,3]⟩) (.lit qZero)))) (target := row_177.three) (by decide +kernel) hx))
  · simp only [rowRule,weights177 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[27,3]⟩) (.lit row_175.five)) (.mul (.lit ⟨[9,1],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[27,3]⟩) (.lit qZero)))) (target := row_177.five) (by decide +kernel) hx))

private theorem weights178 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,0,1] 2 z vs = value x (⟨[1],[26,3]⟩ : Fraction) * z + value x (⟨[-9,-1],[26,3]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[26,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,0,1] + ∑ j : Fin 2, factor (x+7) [1,0,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat178 (x : ℝ) (hx : 0 ≤ x) : node178 (x+7) = render x row_178 := by
  unfold node178
  rw [flat159 x hx, flat44 x hx, flat123 x hx]
  apply rowEq
  · simp only [rowRule,weights178 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_159.unit)) (.mul (.lit ⟨[-9,-1],[26,3]⟩) (.mul (.lit row_44.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[17,2],[26,3]⟩) (.mul (.lit row_123.unit) (.lit row_44.unit))))) (target := row_178.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights178 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_159.three)) (.mul (.lit ⟨[-9,-1],[26,3]⟩) (.lit qZero))) (.mul (.lit ⟨[17,2],[26,3]⟩) (.lit qZero)))) (target := row_178.three) (by decide +kernel) hx))
  · simp only [rowRule,weights178 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_159.five)) (.mul (.lit ⟨[-9,-1],[26,3]⟩) (.lit qZero))) (.mul (.lit ⟨[17,2],[26,3]⟩) (.lit qZero)))) (target := row_178.five) (by decide +kernel) hx))

theorem flat179 (x : ℝ) (hx : 0 ≤ x) : node179 (x+7) = value x row_179.unit := by
  norm_num [node179,single,baseThree,baseFive,render,row_179,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> field_simp (disch := positivity) <;> ring

private theorem weights180 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,0,2] 0 z vs = value x (⟨[1],[27,3]⟩ : Fraction) * z + value x (⟨[18,2],[27,3]⟩ : Fraction) * vs 0 + value x (⟨[-10,-1],[27,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,0,2] + ∑ j : Fin 2, factor (x+7) [1,0,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat180 (x : ℝ) (hx : 0 ≤ x) : node180 (x+7) = render x row_180 := by
  unfold node180
  rw [flat178 x hx, flat44 x hx, flat172 x hx, flat123 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights180 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_178.unit)) (.mul (.lit ⟨[18,2],[27,3]⟩) (.mul (.lit row_44.unit) (.lit row_172.unit)))) (.mul (.lit ⟨[-10,-1],[27,3]⟩) (.mul (.lit row_123.unit) (.lit row_179.unit))))) (target := row_180.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights180 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_178.three)) (.mul (.lit ⟨[18,2],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[27,3]⟩) (.lit qZero)))) (target := row_180.three) (by decide +kernel) hx))
  · simp only [rowRule,weights180 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_178.five)) (.mul (.lit ⟨[18,2],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[27,3]⟩) (.lit qZero)))) (target := row_180.five) (by decide +kernel) hx))

theorem flat181 (x : ℝ) (hx : 0 ≤ x) : node181 (x+7) = render x row_181 := by
  exact flat176 x hx

private theorem weights182 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,1,1] 2 z vs = value x (⟨[1],[26,3]⟩ : Fraction) * z + value x (⟨[-8,-1],[26,3]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[26,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,1,1] + ∑ j : Fin 2, factor (x+7) [0,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat182 (x : ℝ) (hx : 0 ≤ x) : node182 (x+7) = render x row_182 := by
  unfold node182
  rw [flat173 x hx, flat32 x hx, flat174 x hx, flat153 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights182 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_173.unit)) (.mul (.lit ⟨[-8,-1],[26,3]⟩) (.mul (.lit row_32.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[17,2],[26,3]⟩) (.mul (.lit row_153.unit) (.lit row_44.unit))))) (target := row_182.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights182 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_173.three)) (.mul (.lit ⟨[-8,-1],[26,3]⟩) (.lit qZero))) (.mul (.lit ⟨[17,2],[26,3]⟩) (.lit qZero)))) (target := row_182.three) (by decide +kernel) hx))
  · simp only [rowRule,weights182 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[26,3]⟩) (.lit row_173.five)) (.mul (.lit ⟨[-8,-1],[26,3]⟩) (.lit qZero))) (.mul (.lit ⟨[17,2],[26,3]⟩) (.lit qZero)))) (target := row_182.five) (by decide +kernel) hx))

private theorem weights183 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,1,1,1] 3 z vs = value x (⟨[-1],[35,4]⟩ : Fraction) * z + value x (⟨[8,1],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[-17,-2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[26,3],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,1,1,1] + ∑ j : Fin 3, factor (x+7) [0,1,1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat183 (x : ℝ) (hx : 0 ≤ x) : node183 (x+7) = render x row_183 := by
  unfold node183
  rw [flat32 x hx, flat181 x hx, flat153 x hx, flat174 x hx, flat182 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights183 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[-17,-2],[35,4]⟩) (.mul (.lit row_153.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.unit))))) (target := row_183.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights183 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.three)))) (.mul (.lit ⟨[-17,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.three))))) (target := row_183.three) (by decide +kernel) hx))
  · simp only [rowRule,weights183 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.five)))) (.mul (.lit ⟨[-17,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.five))))) (target := row_183.five) (by decide +kernel) hx))

private theorem weights184 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,1,1,1] 2 z vs = value x (⟨[1],[35,4]⟩ : Fraction) * z + value x (⟨[-8,-1],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,1,1,1] + ∑ j : Fin 3, factor (x+7) [0,1,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat184 (x : ℝ) (hx : 0 ≤ x) : node184 (x+7) = render x row_184 := by
  unfold node184
  rw [flat32 x hx, flat181 x hx, flat153 x hx, flat174 x hx, flat182 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights184 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[17,2],[35,4]⟩) (.mul (.lit row_153.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.unit))))) (target := row_184.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights184 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.three)))) (.mul (.lit ⟨[17,2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.three))))) (target := row_184.three) (by decide +kernel) hx))
  · simp only [rowRule,weights184 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.five)))) (.mul (.lit ⟨[17,2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.five))))) (target := row_184.five) (by decide +kernel) hx))

private theorem weights185 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,1,1,1] 1 z vs = value x (⟨[-1],[35,4]⟩ : Fraction) * z + value x (⟨[8,1],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[-9,-1],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,1,1,1] + ∑ j : Fin 3, factor (x+7) [0,1,1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat185 (x : ℝ) (hx : 0 ≤ x) : node185 (x+7) = render x row_185 := by
  unfold node185
  rw [flat32 x hx, flat181 x hx, flat153 x hx, flat174 x hx, flat182 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights185 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[18,2],[35,4]⟩) (.mul (.lit row_153.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[-9,-1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.unit))))) (target := row_185.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights185 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.three)))) (.mul (.lit ⟨[18,2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.three))))) (target := row_185.three) (by decide +kernel) hx))
  · simp only [rowRule,weights185 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.five)))) (.mul (.lit ⟨[18,2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.five))))) (target := row_185.five) (by decide +kernel) hx))

theorem flat186 (x : ℝ) (hx : 0 ≤ x) : node186 (x+7) = render x row_186 := by
  exact flat178 x hx

private theorem weights187 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,0,1] 3 z vs = value x (⟨[-1],[35,4]⟩ : Fraction) * z + value x (⟨[9,1],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[26,3],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,0,1] + ∑ j : Fin 3, factor (x+7) [1,1,0,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat187 (x : ℝ) (hx : 0 ≤ x) : node187 (x+7) = render x row_187 := by
  unfold node187
  rw [flat44 x hx, flat186 x hx, flat172 x hx, flat123 x hx, flat175 x hx]
  apply rowEq
  · simp only [rowRule,weights187 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_186.unit)))) (.mul (.lit ⟨[-18,-2],[35,4]⟩) (.mul (.lit row_172.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.unit))))) (target := row_187.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights187 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_186.three)))) (.mul (.lit ⟨[-18,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.three))))) (target := row_187.three) (by decide +kernel) hx))
  · simp only [rowRule,weights187 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_186.five)))) (.mul (.lit ⟨[-18,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.five))))) (target := row_187.five) (by decide +kernel) hx))

private theorem weights188 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,1,1,1] 0 z vs = value x (⟨[1],[35,4]⟩ : Fraction) * z + value x (⟨[27,3],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,1,1,1] + ∑ j : Fin 3, factor (x+7) [0,1,1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat188 (x : ℝ) (hx : 0 ≤ x) : node188 (x+7) = render x row_188 := by
  unfold node188
  rw [flat32 x hx, flat181 x hx, flat153 x hx, flat174 x hx, flat182 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights188 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[27,3],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[-18,-2],[35,4]⟩) (.mul (.lit row_153.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.unit))))) (target := row_188.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights188 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[27,3],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.three)))) (.mul (.lit ⟨[-18,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.three))))) (target := row_188.three) (by decide +kernel) hx))
  · simp only [rowRule,weights188 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[27,3],[35,4]⟩) (.mul (.lit row_32.unit) (.lit row_181.five)))) (.mul (.lit ⟨[-18,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_182.five))))) (target := row_188.five) (by decide +kernel) hx))

private theorem weights189 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,1,1] 3 z vs = value x (⟨[-1],[36,4]⟩ : Fraction) * z + value x (⟨[9,1],[36,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[36,4]⟩ : Fraction) * vs 1 + value x (⟨[27,3],[36,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,1,1] + ∑ j : Fin 3, factor (x+7) [1,1,1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat189 (x : ℝ) (hx : 0 ≤ x) : node189 (x+7) = render x row_189 := by
  unfold node189
  rw [flat44 x hx, flat181 x hx, flat172 x hx, flat174 x hx, flat176 x hx]
  apply rowEq
  · simp only [rowRule,weights189 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[-18,-2],[36,4]⟩) (.mul (.lit row_172.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[27,3],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.unit))))) (target := row_189.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights189 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_181.three)))) (.mul (.lit ⟨[-18,-2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[27,3],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.three))))) (target := row_189.three) (by decide +kernel) hx))
  · simp only [rowRule,weights189 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_181.five)))) (.mul (.lit ⟨[-18,-2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[27,3],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.five))))) (target := row_189.five) (by decide +kernel) hx))

private theorem weights190 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,1,1] 2 z vs = value x (⟨[1],[36,4]⟩ : Fraction) * z + value x (⟨[-9,-1],[36,4]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[36,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[36,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1,1] + ∑ j : Fin 3, factor (x+7) [1,1,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat190 (x : ℝ) (hx : 0 ≤ x) : node190 (x+7) = render x row_190 := by
  unfold node190
  rw [flat44 x hx, flat181 x hx, flat172 x hx, flat174 x hx, flat176 x hx]
  apply rowEq
  · simp only [rowRule,weights190 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[18,2],[36,4]⟩) (.mul (.lit row_172.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.unit))))) (target := row_190.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights190 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_181.three)))) (.mul (.lit ⟨[18,2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.three))))) (target := row_190.three) (by decide +kernel) hx))
  · simp only [rowRule,weights190 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_181.five)))) (.mul (.lit ⟨[18,2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.five))))) (target := row_190.five) (by decide +kernel) hx))

private theorem weights191 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,0,1,1] 2 z vs = value x (⟨[1],[35,4]⟩ : Fraction) * z + value x (⟨[-9,-1],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,0,1,1] + ∑ j : Fin 3, factor (x+7) [1,0,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat191 (x : ℝ) (hx : 0 ≤ x) : node191 (x+7) = render x row_191 := by
  unfold node191
  rw [flat44 x hx, flat175 x hx, flat123 x hx, flat174 x hx, flat178 x hx]
  apply rowEq
  · simp only [rowRule,weights191 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[17,2],[35,4]⟩) (.mul (.lit row_123.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_178.unit))))) (target := row_191.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights191 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.three)))) (.mul (.lit ⟨[17,2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_178.three))))) (target := row_191.three) (by decide +kernel) hx))
  · simp only [rowRule,weights191 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.five)))) (.mul (.lit ⟨[17,2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_178.five))))) (target := row_191.five) (by decide +kernel) hx))

theorem flat192 (x : ℝ) (hx : 0 ≤ x) : node192 (x+7) = render x row_192 := by
  exact flat191 x hx

private theorem weights193 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,0,2] 1 z vs = value x (⟨[-1],[36,4]⟩ : Fraction) * z + value x (⟨[9,1],[36,4]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[36,4]⟩ : Fraction) * vs 1 + value x (⟨[-10,-1],[36,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,0,2] + ∑ j : Fin 3, factor (x+7) [1,1,0,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat193 (x : ℝ) (hx : 0 ≤ x) : node193 (x+7) = render x row_193 := by
  unfold node193
  rw [flat44 x hx, flat180 x hx, flat172 x hx, flat175 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights193 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_180.unit)))) (.mul (.lit ⟨[18,2],[36,4]⟩) (.mul (.lit row_172.unit) (.lit row_172.unit)))) (.mul (.lit ⟨[-10,-1],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_175.unit))))) (target := row_193.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights193 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_180.three)))) (.mul (.lit ⟨[18,2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_175.three))))) (target := row_193.three) (by decide +kernel) hx))
  · simp only [rowRule,weights193 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_180.five)))) (.mul (.lit ⟨[18,2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_175.five))))) (target := row_193.five) (by decide +kernel) hx))

private theorem weights194 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [1,2] 0 z vs = value x (⟨[1],[19,2]⟩ : Fraction) * z + value x (⟨[10,1],[19,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,2] + ∑ j : Fin 1, factor (x+7) [1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat194 (x : ℝ) (hx : 0 ≤ x) : node194 (x+7) = value x row_194.unit := by
  unfold node194
  rw [flat44 x hx, flat179 x hx]
  simp only [rowRule,weights194 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[19,2]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[19,2]⟩) (.mul (.lit row_44.unit) (.lit row_179.unit))))) (target := row_194.unit) (by decide +kernel) hx))

private theorem weights195 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,0,1,2] 0 z vs = value x (⟨[1],[36,4]⟩ : Fraction) * z + value x (⟨[27,3],[36,4]⟩ : Fraction) * vs 0 + value x (⟨[-19,-2],[36,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[36,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,0,1,2] + ∑ j : Fin 3, factor (x+7) [1,0,1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat195 (x : ℝ) (hx : 0 ≤ x) : node195 (x+7) = render x row_195 := by
  unfold node195
  rw [flat44 x hx, flat176 x hx, flat123 x hx, flat194 x hx, flat178 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights195 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[27,3],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[-19,-2],[36,4]⟩) (.mul (.lit row_123.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[10,1],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_178.unit))))) (target := row_195.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights195 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[27,3],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.three)))) (.mul (.lit ⟨[-19,-2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_178.three))))) (target := row_195.three) (by decide +kernel) hx))
  · simp only [rowRule,weights195 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[27,3],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_176.five)))) (.mul (.lit ⟨[-19,-2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_178.five))))) (target := row_195.five) (by decide +kernel) hx))

private theorem weights196 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,0,1,1] 3 z vs = value x (⟨[-1],[35,4]⟩ : Fraction) * z + value x (⟨[9,1],[35,4]⟩ : Fraction) * vs 0 + value x (⟨[-17,-2],[35,4]⟩ : Fraction) * vs 1 + value x (⟨[26,3],[35,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,0,1,1] + ∑ j : Fin 3, factor (x+7) [1,0,1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat196 (x : ℝ) (hx : 0 ≤ x) : node196 (x+7) = render x row_196 := by
  unfold node196
  rw [flat44 x hx, flat175 x hx, flat123 x hx, flat174 x hx, flat178 x hx]
  apply rowEq
  · simp only [rowRule,weights196 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[-17,-2],[35,4]⟩) (.mul (.lit row_123.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_178.unit))))) (target := row_196.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights196 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.three)))) (.mul (.lit ⟨[-17,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_178.three))))) (target := row_196.three) (by decide +kernel) hx))
  · simp only [rowRule,weights196 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[35,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_175.five)))) (.mul (.lit ⟨[-17,-2],[35,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[35,4]⟩) (.mul (.lit row_44.unit) (.lit row_178.five))))) (target := row_196.five) (by decide +kernel) hx))

theorem flat197 (x : ℝ) (hx : 0 ≤ x) : node197 (x+7) = render x row_197 := by
  exact flat196 x hx

private theorem weights198 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,0,1] 0 z vs = value x (⟨[1],[33,4]⟩ : Fraction) * z + value x (⟨[25,3],[33,4]⟩ : Fraction) * vs 0 + value x (⟨[-17,-2],[33,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[33,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,0,0,1] + ∑ j : Fin 3, factor (x+7) [0,0,0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat198 (x : ℝ) (hx : 0 ≤ x) : node198 (x+7) = render x row_198 := by
  unfold node198
  rw [flat32 x hx, flat159 x hx, flat35 x hx, flat123 x hx, flat40 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights198 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[25,3],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.unit)))) (.mul (.lit ⟨[-17,-2],[33,4]⟩) (.mul (.lit row_35.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[9,1],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.unit))))) (target := row_198.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights198 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[25,3],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.three)))) (.mul (.lit ⟨[-17,-2],[33,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.three))))) (target := row_198.three) (by decide +kernel) hx))
  · simp only [rowRule,weights198 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[25,3],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.five)))) (.mul (.lit ⟨[-17,-2],[33,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.five))))) (target := row_198.five) (by decide +kernel) hx))

private theorem weights199 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,0,1] 3 z vs = value x (⟨[-1],[41,5]⟩ : Fraction) * z + value x (⟨[8,1],[41,5]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[41,5]⟩ : Fraction) * vs 1 + value x (⟨[24,3],[41,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[41,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,0,0,1] + ∑ j : Fin 4, factor (x+7) [0,0,0,0,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat199 (x : ℝ) (hx : 0 ≤ x) : node199 (x+7) = render x row_199 := by
  unfold node199
  rw [flat137 x hx, flat32 x hx, flat198 x hx, flat35 x hx, flat159 x hx, flat40 x hx, flat123 x hx, flat118 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights199 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[41,5]⟩) (.lit row_137.unit)) (.mul (.lit ⟨[8,1],[41,5]⟩) (.mul (.lit row_32.unit) (.lit row_198.unit)))) (.mul (.lit ⟨[-16,-2],[41,5]⟩) (.mul (.lit row_35.unit) (.lit row_159.unit)))) (.mul (.lit ⟨[24,3],[41,5]⟩) (.mul (.lit row_123.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[9,1],[41,5]⟩) (.mul (.lit row_44.unit) (.lit row_118.unit))))) (target := row_199.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights199 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[41,5]⟩) (.lit row_137.three)) (.mul (.lit ⟨[8,1],[41,5]⟩) (.mul (.lit row_32.unit) (.lit row_198.three)))) (.mul (.lit ⟨[-16,-2],[41,5]⟩) (.mul (.lit row_35.unit) (.lit row_159.three)))) (.mul (.lit ⟨[24,3],[41,5]⟩) (.mul (.lit row_123.unit) (.lit row_40.three)))) (.mul (.lit ⟨[9,1],[41,5]⟩) (.mul (.lit row_44.unit) (.lit row_118.three))))) (target := row_199.three) (by decide +kernel) hx))
  · simp only [rowRule,weights199 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[41,5]⟩) (.lit row_137.five)) (.mul (.lit ⟨[8,1],[41,5]⟩) (.mul (.lit row_32.unit) (.lit row_198.five)))) (.mul (.lit ⟨[-16,-2],[41,5]⟩) (.mul (.lit row_35.unit) (.lit row_159.five)))) (.mul (.lit ⟨[24,3],[41,5]⟩) (.mul (.lit row_123.unit) (.lit row_40.five)))) (.mul (.lit ⟨[9,1],[41,5]⟩) (.mul (.lit row_44.unit) (.lit row_118.five))))) (target := row_199.five) (by decide +kernel) hx))

end A181199.CertifiedPathOracle
