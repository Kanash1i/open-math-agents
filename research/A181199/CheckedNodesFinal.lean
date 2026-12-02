import CheckedNodesE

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

private theorem weights255 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,2,2,2] 2 z vs = value x (⟨[1],[39,4]⟩ : Fraction) * z + value x (⟨[-9,-1],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,2,2,2] + ∑ j : Fin 3, factor (x+7) [1,2,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat255 (x : ℝ) (hx : 0 ≤ x) : node255 (x+7) = render x row_255 := by
  unfold node255
  rw [flat44 x hx, flat252 x hx, flat224 x hx, flat245 x hx, flat253 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights255 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[19,2],[39,4]⟩) (.mul (.lit row_224.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.unit))))) (target := row_255.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights255 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.three)))) (.mul (.lit ⟨[19,2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.three))))) (target := row_255.three) (by decide +kernel) hx))
  · simp only [rowRule,weights255 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.five)))) (.mul (.lit ⟨[19,2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.five))))) (target := row_255.five) (by decide +kernel) hx))

private theorem weights256 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,2,2,2] 1 z vs = value x (⟨[-1],[39,4]⟩ : Fraction) * z + value x (⟨[9,1],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[-10,-1],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,2,2,2] + ∑ j : Fin 3, factor (x+7) [1,2,2,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat256 (x : ℝ) (hx : 0 ≤ x) : node256 (x+7) = render x row_256 := by
  unfold node256
  rw [flat44 x hx, flat252 x hx, flat224 x hx, flat245 x hx, flat253 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights256 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[20,2],[39,4]⟩) (.mul (.lit row_224.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[-10,-1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.unit))))) (target := row_256.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights256 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.three)))) (.mul (.lit ⟨[20,2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.three))))) (target := row_256.three) (by decide +kernel) hx))
  · simp only [rowRule,weights256 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.five)))) (.mul (.lit ⟨[20,2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.five))))) (target := row_256.five) (by decide +kernel) hx))

theorem flat257 (x : ℝ) (hx : 0 ≤ x) : node257 (x+7) = render x row_257 := by
  exact flat249 x hx

private theorem weights258 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,2,1,2] 3 z vs = value x (⟨[-1],[39,4]⟩ : Fraction) * z + value x (⟨[10,1],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[29,3],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [2,2,1,2] + ∑ j : Fin 3, factor (x+7) [2,2,1,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat258 (x : ℝ) (hx : 0 ≤ x) : node258 (x+7) = render x row_258 := by
  unfold node258
  rw [flat179 x hx, flat257 x hx, flat243 x hx, flat194 x hx, flat246 x hx]
  apply rowEq
  · simp only [rowRule,weights258 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_257.unit)))) (.mul (.lit ⟨[-20,-2],[39,4]⟩) (.mul (.lit row_243.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.unit))))) (target := row_258.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights258 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_257.three)))) (.mul (.lit ⟨[-20,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.three))))) (target := row_258.three) (by decide +kernel) hx))
  · simp only [rowRule,weights258 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_257.five)))) (.mul (.lit ⟨[-20,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.five))))) (target := row_258.five) (by decide +kernel) hx))

private theorem weights259 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,2,2,2] 0 z vs = value x (⟨[1],[39,4]⟩ : Fraction) * z + value x (⟨[30,3],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,2,2,2] + ∑ j : Fin 3, factor (x+7) [1,2,2,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat259 (x : ℝ) (hx : 0 ≤ x) : node259 (x+7) = render x row_259 := by
  unfold node259
  rw [flat44 x hx, flat252 x hx, flat224 x hx, flat245 x hx, flat253 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights259 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[30,3],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[-20,-2],[39,4]⟩) (.mul (.lit row_224.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.unit))))) (target := row_259.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights259 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[30,3],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.three)))) (.mul (.lit ⟨[-20,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.three))))) (target := row_259.three) (by decide +kernel) hx))
  · simp only [rowRule,weights259 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[30,3],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.five)))) (.mul (.lit ⟨[-20,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.five))))) (target := row_259.five) (by decide +kernel) hx))

private theorem weights260 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,2,2,2] 3 z vs = value x (⟨[-1],[40,4]⟩ : Fraction) * z + value x (⟨[10,1],[40,4]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[40,4]⟩ : Fraction) * vs 1 + value x (⟨[30,3],[40,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [2,2,2,2] + ∑ j : Fin 3, factor (x+7) [2,2,2,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat260 (x : ℝ) (hx : 0 ≤ x) : node260 (x+7) = render x row_260 := by
  unfold node260
  rw [flat179 x hx, flat252 x hx, flat243 x hx, flat245 x hx, flat247 x hx]
  apply rowEq
  · simp only [rowRule,weights260 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[-20,-2],[40,4]⟩) (.mul (.lit row_243.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[30,3],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.unit))))) (target := row_260.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights260 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_252.three)))) (.mul (.lit ⟨[-20,-2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[30,3],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.three))))) (target := row_260.three) (by decide +kernel) hx))
  · simp only [rowRule,weights260 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_252.five)))) (.mul (.lit ⟨[-20,-2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[30,3],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.five))))) (target := row_260.five) (by decide +kernel) hx))

private theorem weights261 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,2,2,2] 2 z vs = value x (⟨[1],[40,4]⟩ : Fraction) * z + value x (⟨[-10,-1],[40,4]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[40,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[40,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,2,2,2] + ∑ j : Fin 3, factor (x+7) [2,2,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat261 (x : ℝ) (hx : 0 ≤ x) : node261 (x+7) = render x row_261 := by
  unfold node261
  rw [flat179 x hx, flat252 x hx, flat243 x hx, flat245 x hx, flat247 x hx]
  apply rowEq
  · simp only [rowRule,weights261 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-10,-1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[20,2],[40,4]⟩) (.mul (.lit row_243.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.unit))))) (target := row_261.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights261 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-10,-1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_252.three)))) (.mul (.lit ⟨[20,2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.three))))) (target := row_261.three) (by decide +kernel) hx))
  · simp only [rowRule,weights261 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-10,-1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_252.five)))) (.mul (.lit ⟨[20,2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.five))))) (target := row_261.five) (by decide +kernel) hx))

private theorem weights262 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,1,2,2] 2 z vs = value x (⟨[1],[39,4]⟩ : Fraction) * z + value x (⟨[-10,-1],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,1,2,2] + ∑ j : Fin 3, factor (x+7) [2,1,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat262 (x : ℝ) (hx : 0 ≤ x) : node262 (x+7) = render x row_262 := by
  unfold node262
  rw [flat179 x hx, flat246 x hx, flat194 x hx, flat245 x hx, flat249 x hx]
  apply rowEq
  · simp only [rowRule,weights262 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-10,-1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[19,2],[39,4]⟩) (.mul (.lit row_194.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_249.unit))))) (target := row_262.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights262 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-10,-1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.three)))) (.mul (.lit ⟨[19,2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_249.three))))) (target := row_262.three) (by decide +kernel) hx))
  · simp only [rowRule,weights262 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-10,-1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.five)))) (.mul (.lit ⟨[19,2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_249.five))))) (target := row_262.five) (by decide +kernel) hx))

theorem flat263 (x : ℝ) (hx : 0 ≤ x) : node263 (x+7) = render x row_263 := by
  exact flat262 x hx

private theorem weights264 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,2,1,3] 1 z vs = value x (⟨[-1],[40,4]⟩ : Fraction) * z + value x (⟨[10,1],[40,4]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[40,4]⟩ : Fraction) * vs 1 + value x (⟨[-11,-1],[40,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,2,1,3] + ∑ j : Fin 3, factor (x+7) [2,2,1,3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat264 (x : ℝ) (hx : 0 ≤ x) : node264 (x+7) = render x row_264 := by
  unfold node264
  rw [flat179 x hx, flat251 x hx, flat243 x hx, flat246 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights264 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_251.unit)))) (.mul (.lit ⟨[20,2],[40,4]⟩) (.mul (.lit row_243.unit) (.lit row_243.unit)))) (.mul (.lit ⟨[-11,-1],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_246.unit))))) (target := row_264.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights264 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_251.three)))) (.mul (.lit ⟨[20,2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-11,-1],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_246.three))))) (target := row_264.three) (by decide +kernel) hx))
  · simp only [rowRule,weights264 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_251.five)))) (.mul (.lit ⟨[20,2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-11,-1],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_246.five))))) (target := row_264.five) (by decide +kernel) hx))

private theorem weights265 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [2,3] 0 z vs = value x (⟨[1],[21,2]⟩ : Fraction) * z + value x (⟨[11,1],[21,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,3] + ∑ j : Fin 1, factor (x+7) [2,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat265 (x : ℝ) (hx : 0 ≤ x) : node265 (x+7) = value x row_265.unit := by
  unfold node265
  rw [flat179 x hx, flat250 x hx]
  simp only [rowRule,weights265 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[21,2]⟩) (.lit qZero)) (.mul (.lit ⟨[11,1],[21,2]⟩) (.mul (.lit row_179.unit) (.lit row_250.unit))))) (target := row_265.unit) (by decide +kernel) hx))

private theorem weights266 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,1,2,3] 0 z vs = value x (⟨[1],[40,4]⟩ : Fraction) * z + value x (⟨[30,3],[40,4]⟩ : Fraction) * vs 0 + value x (⟨[-21,-2],[40,4]⟩ : Fraction) * vs 1 + value x (⟨[11,1],[40,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,1,2,3] + ∑ j : Fin 3, factor (x+7) [2,1,2,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat266 (x : ℝ) (hx : 0 ≤ x) : node266 (x+7) = render x row_266 := by
  unfold node266
  rw [flat179 x hx, flat247 x hx, flat194 x hx, flat265 x hx, flat249 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights266 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[30,3],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[-21,-2],[40,4]⟩) (.mul (.lit row_194.unit) (.lit row_265.unit)))) (.mul (.lit ⟨[11,1],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_249.unit))))) (target := row_266.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights266 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[30,3],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.three)))) (.mul (.lit ⟨[-21,-2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[11,1],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_249.three))))) (target := row_266.three) (by decide +kernel) hx))
  · simp only [rowRule,weights266 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[30,3],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_247.five)))) (.mul (.lit ⟨[-21,-2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[11,1],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_249.five))))) (target := row_266.five) (by decide +kernel) hx))

private theorem weights267 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,1,2,2] 3 z vs = value x (⟨[-1],[39,4]⟩ : Fraction) * z + value x (⟨[10,1],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[-19,-2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[29,3],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [2,1,2,2] + ∑ j : Fin 3, factor (x+7) [2,1,2,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat267 (x : ℝ) (hx : 0 ≤ x) : node267 (x+7) = render x row_267 := by
  unfold node267
  rw [flat179 x hx, flat246 x hx, flat194 x hx, flat245 x hx, flat249 x hx]
  apply rowEq
  · simp only [rowRule,weights267 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[-19,-2],[39,4]⟩) (.mul (.lit row_194.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_249.unit))))) (target := row_267.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights267 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.three)))) (.mul (.lit ⟨[-19,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_249.three))))) (target := row_267.three) (by decide +kernel) hx))
  · simp only [rowRule,weights267 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_246.five)))) (.mul (.lit ⟨[-19,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_249.five))))) (target := row_267.five) (by decide +kernel) hx))

theorem flat268 (x : ℝ) (hx : 0 ≤ x) : node268 (x+7) = render x row_268 := by
  exact flat267 x hx

private theorem weights269 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,1,2] 0 z vs = value x (⟨[1],[37,4]⟩ : Fraction) * z + value x (⟨[28,3],[37,4]⟩ : Fraction) * vs 0 + value x (⟨[-19,-2],[37,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[37,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,1,1,2] + ∑ j : Fin 3, factor (x+7) [1,1,1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat269 (x : ℝ) (hx : 0 ≤ x) : node269 (x+7) = render x row_269 := by
  unfold node269
  rw [flat44 x hx, flat230 x hx, flat172 x hx, flat194 x hx, flat176 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights269 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[28,3],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.unit)))) (.mul (.lit ⟨[-19,-2],[37,4]⟩) (.mul (.lit row_172.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[10,1],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.unit))))) (target := row_269.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights269 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[28,3],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.three)))) (.mul (.lit ⟨[-19,-2],[37,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.three))))) (target := row_269.three) (by decide +kernel) hx))
  · simp only [rowRule,weights269 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[28,3],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.five)))) (.mul (.lit ⟨[-19,-2],[37,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.five))))) (target := row_269.five) (by decide +kernel) hx))

private theorem weights270 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,1,2] 3 z vs = value x (⟨[-1],[46,5]⟩ : Fraction) * z + value x (⟨[9,1],[46,5]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[46,5]⟩ : Fraction) * vs 1 + value x (⟨[27,3],[46,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[46,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,1,1,2] + ∑ j : Fin 4, factor (x+7) [1,1,1,1,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat270 (x : ℝ) (hx : 0 ≤ x) : node270 (x+7) = render x row_270 := by
  unfold node270
  rw [flat208 x hx, flat44 x hx, flat269 x hx, flat172 x hx, flat230 x hx, flat176 x hx, flat194 x hx, flat189 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights270 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[46,5]⟩) (.lit row_208.unit)) (.mul (.lit ⟨[9,1],[46,5]⟩) (.mul (.lit row_44.unit) (.lit row_269.unit)))) (.mul (.lit ⟨[-18,-2],[46,5]⟩) (.mul (.lit row_172.unit) (.lit row_230.unit)))) (.mul (.lit ⟨[27,3],[46,5]⟩) (.mul (.lit row_194.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[10,1],[46,5]⟩) (.mul (.lit row_179.unit) (.lit row_189.unit))))) (target := row_270.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights270 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[46,5]⟩) (.lit row_208.three)) (.mul (.lit ⟨[9,1],[46,5]⟩) (.mul (.lit row_44.unit) (.lit row_269.three)))) (.mul (.lit ⟨[-18,-2],[46,5]⟩) (.mul (.lit row_172.unit) (.lit row_230.three)))) (.mul (.lit ⟨[27,3],[46,5]⟩) (.mul (.lit row_194.unit) (.lit row_176.three)))) (.mul (.lit ⟨[10,1],[46,5]⟩) (.mul (.lit row_179.unit) (.lit row_189.three))))) (target := row_270.three) (by decide +kernel) hx))
  · simp only [rowRule,weights270 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[46,5]⟩) (.lit row_208.five)) (.mul (.lit ⟨[9,1],[46,5]⟩) (.mul (.lit row_44.unit) (.lit row_269.five)))) (.mul (.lit ⟨[-18,-2],[46,5]⟩) (.mul (.lit row_172.unit) (.lit row_230.five)))) (.mul (.lit ⟨[27,3],[46,5]⟩) (.mul (.lit row_194.unit) (.lit row_176.five)))) (.mul (.lit ⟨[10,1],[46,5]⟩) (.mul (.lit row_179.unit) (.lit row_189.five))))) (target := row_270.five) (by decide +kernel) hx))

private theorem weights271 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,1,2] 2 z vs = value x (⟨[1],[28,3]⟩ : Fraction) * z + value x (⟨[-9,-1],[28,3]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[28,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,2] + ∑ j : Fin 2, factor (x+7) [1,1,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat271 (x : ℝ) (hx : 0 ≤ x) : node271 (x+7) = render x row_271 := by
  unfold node271
  rw [flat176 x hx, flat44 x hx, flat194 x hx, flat172 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights271 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_176.unit)) (.mul (.lit ⟨[-9,-1],[28,3]⟩) (.mul (.lit row_44.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[18,2],[28,3]⟩) (.mul (.lit row_172.unit) (.lit row_179.unit))))) (target := row_271.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights271 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_176.three)) (.mul (.lit ⟨[-9,-1],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[18,2],[28,3]⟩) (.lit qZero)))) (target := row_271.three) (by decide +kernel) hx))
  · simp only [rowRule,weights271 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_176.five)) (.mul (.lit ⟨[-9,-1],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[18,2],[28,3]⟩) (.lit qZero)))) (target := row_271.five) (by decide +kernel) hx))

private theorem weights272 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,2,2] 0 z vs = value x (⟨[1],[38,4]⟩ : Fraction) * z + value x (⟨[29,3],[38,4]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[38,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[38,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,1,2,2] + ∑ j : Fin 3, factor (x+7) [1,1,2,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat272 (x : ℝ) (hx : 0 ≤ x) : node272 (x+7) = render x row_272 := by
  unfold node272
  rw [flat44 x hx, flat246 x hx, flat172 x hx, flat245 x hx, flat271 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights272 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[29,3],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[-20,-2],[38,4]⟩) (.mul (.lit row_172.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[10,1],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_271.unit))))) (target := row_272.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights272 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[29,3],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_246.three)))) (.mul (.lit ⟨[-20,-2],[38,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_271.three))))) (target := row_272.three) (by decide +kernel) hx))
  · simp only [rowRule,weights272 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[29,3],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_246.five)))) (.mul (.lit ⟨[-20,-2],[38,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_271.five))))) (target := row_272.five) (by decide +kernel) hx))

private theorem weights273 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,1,2] 3 z vs = value x (⟨[-1],[37,4]⟩ : Fraction) * z + value x (⟨[9,1],[37,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[37,4]⟩ : Fraction) * vs 1 + value x (⟨[27,3],[37,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,1,2] + ∑ j : Fin 3, factor (x+7) [1,1,1,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat273 (x : ℝ) (hx : 0 ≤ x) : node273 (x+7) = render x row_273 := by
  unfold node273
  rw [flat44 x hx, flat230 x hx, flat172 x hx, flat194 x hx, flat176 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights273 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.unit)))) (.mul (.lit ⟨[-18,-2],[37,4]⟩) (.mul (.lit row_172.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[27,3],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.unit))))) (target := row_273.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights273 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.three)))) (.mul (.lit ⟨[-18,-2],[37,4]⟩) (.lit qZero))) (.mul (.lit ⟨[27,3],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.three))))) (target := row_273.three) (by decide +kernel) hx))
  · simp only [rowRule,weights273 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.five)))) (.mul (.lit ⟨[-18,-2],[37,4]⟩) (.lit qZero))) (.mul (.lit ⟨[27,3],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.five))))) (target := row_273.five) (by decide +kernel) hx))

private theorem weights274 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,2,2] 2 z vs = value x (⟨[1],[47,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[47,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[47,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[47,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[47,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1,2,2] + ∑ j : Fin 4, factor (x+7) [1,1,1,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat274 (x : ℝ) (hx : 0 ≤ x) : node274 (x+7) = render x row_274 := by
  unfold node274
  rw [flat270 x hx, flat44 x hx, flat272 x hx, flat172 x hx, flat246 x hx, flat176 x hx, flat245 x hx, flat273 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights274 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[47,5]⟩) (.lit row_270.unit)) (.mul (.lit ⟨[-9,-1],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_272.unit)))) (.mul (.lit ⟨[18,2],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[20,2],[47,5]⟩) (.mul (.lit row_245.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[-10,-1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_273.unit))))) (target := row_274.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights274 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[47,5]⟩) (.lit row_270.three)) (.mul (.lit ⟨[-9,-1],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_272.three)))) (.mul (.lit ⟨[18,2],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_246.three)))) (.mul (.lit ⟨[20,2],[47,5]⟩) (.mul (.lit row_245.unit) (.lit row_176.three)))) (.mul (.lit ⟨[-10,-1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_273.three))))) (target := row_274.three) (by decide +kernel) hx))
  · simp only [rowRule,weights274 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[47,5]⟩) (.lit row_270.five)) (.mul (.lit ⟨[-9,-1],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_272.five)))) (.mul (.lit ⟨[18,2],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_246.five)))) (.mul (.lit ⟨[20,2],[47,5]⟩) (.mul (.lit row_245.unit) (.lit row_176.five)))) (.mul (.lit ⟨[-10,-1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_273.five))))) (target := row_274.five) (by decide +kernel) hx))

private theorem weights275 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,2,2] 3 z vs = value x (⟨[-1],[38,4]⟩ : Fraction) * z + value x (⟨[9,1],[38,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[38,4]⟩ : Fraction) * vs 1 + value x (⟨[28,3],[38,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,2,2] + ∑ j : Fin 3, factor (x+7) [1,1,2,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat275 (x : ℝ) (hx : 0 ≤ x) : node275 (x+7) = render x row_275 := by
  unfold node275
  rw [flat44 x hx, flat246 x hx, flat172 x hx, flat245 x hx, flat271 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights275 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[-18,-2],[38,4]⟩) (.mul (.lit row_172.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[28,3],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_271.unit))))) (target := row_275.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights275 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_246.three)))) (.mul (.lit ⟨[-18,-2],[38,4]⟩) (.lit qZero))) (.mul (.lit ⟨[28,3],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_271.three))))) (target := row_275.three) (by decide +kernel) hx))
  · simp only [rowRule,weights275 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_246.five)))) (.mul (.lit ⟨[-18,-2],[38,4]⟩) (.lit qZero))) (.mul (.lit ⟨[28,3],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_271.five))))) (target := row_275.five) (by decide +kernel) hx))

private theorem weights276 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,2,2,2] 1 z vs = value x (⟨[-1],[48,5]⟩ : Fraction) * z + value x (⟨[9,1],[48,5]⟩ : Fraction) * vs 0 + value x (⟨[30,3],[48,5]⟩ : Fraction) * vs 1 + value x (⟨[-20,-2],[48,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[48,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,2,2,2] + ∑ j : Fin 4, factor (x+7) [1,1,2,2,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat276 (x : ℝ) (hx : 0 ≤ x) : node276 (x+7) = render x row_276 := by
  unfold node276
  rw [flat274 x hx, flat44 x hx, flat259 x hx, flat172 x hx, flat252 x hx, flat271 x hx, flat245 x hx, flat275 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights276 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[48,5]⟩) (.lit row_274.unit)) (.mul (.lit ⟨[9,1],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_259.unit)))) (.mul (.lit ⟨[30,3],[48,5]⟩) (.mul (.lit row_172.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[-20,-2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_271.unit)))) (.mul (.lit ⟨[10,1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_275.unit))))) (target := row_276.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights276 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[48,5]⟩) (.lit row_274.three)) (.mul (.lit ⟨[9,1],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_259.three)))) (.mul (.lit ⟨[30,3],[48,5]⟩) (.mul (.lit row_172.unit) (.lit row_252.three)))) (.mul (.lit ⟨[-20,-2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_271.three)))) (.mul (.lit ⟨[10,1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_275.three))))) (target := row_276.three) (by decide +kernel) hx))
  · simp only [rowRule,weights276 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[48,5]⟩) (.lit row_274.five)) (.mul (.lit ⟨[9,1],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_259.five)))) (.mul (.lit ⟨[30,3],[48,5]⟩) (.mul (.lit row_172.unit) (.lit row_252.five)))) (.mul (.lit ⟨[-20,-2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_271.five)))) (.mul (.lit ⟨[10,1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_275.five))))) (target := row_276.five) (by decide +kernel) hx))

theorem flat277 (x : ℝ) (hx : 0 ≤ x) : node277 (x+7) = render x row_277 := by
  exact flat260 x hx

private theorem weights278 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,2,2,2,2] 0 z vs = value x (⟨[1],[49,5]⟩ : Fraction) * z + value x (⟨[40,4],[49,5]⟩ : Fraction) * vs 0 + value x (⟨[-30,-3],[49,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[49,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[49,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,2,2,2,2] + ∑ j : Fin 4, factor (x+7) [1,2,2,2,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat278 (x : ℝ) (hx : 0 ≤ x) : node278 (x+7) = render x row_278 := by
  unfold node278
  rw [flat276 x hx, flat44 x hx, flat277 x hx, flat224 x hx, flat252 x hx, flat253 x hx, flat245 x hx, flat254 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights278 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_276.unit)) (.mul (.lit ⟨[40,4],[49,5]⟩) (.mul (.lit row_44.unit) (.lit row_277.unit)))) (.mul (.lit ⟨[-30,-3],[49,5]⟩) (.mul (.lit row_224.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_253.unit)))) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_254.unit))))) (target := row_278.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights278 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_276.three)) (.mul (.lit ⟨[40,4],[49,5]⟩) (.mul (.lit row_44.unit) (.lit row_277.three)))) (.mul (.lit ⟨[-30,-3],[49,5]⟩) (.mul (.lit row_224.unit) (.lit row_252.three)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_253.three)))) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_254.three))))) (target := row_278.three) (by decide +kernel) hx))
  · simp only [rowRule,weights278 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_276.five)) (.mul (.lit ⟨[40,4],[49,5]⟩) (.mul (.lit row_44.unit) (.lit row_277.five)))) (.mul (.lit ⟨[-30,-3],[49,5]⟩) (.mul (.lit row_224.unit) (.lit row_252.five)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_253.five)))) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_254.five))))) (target := row_278.five) (by decide +kernel) hx))

private theorem weights279 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,2,2,2] 4 z vs = value x (⟨[1],[50,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[-30,-3],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[40,4],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [2,2,2,2,2] + ∑ j : Fin 4, factor (x+7) [2,2,2,2,2] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat279 (x : ℝ) (hx : 0 ≤ x) : node279 (x+7) = render x row_279 := by
  unfold node279
  rw [flat278 x hx, flat179 x hx, flat277 x hx, flat243 x hx, flat252 x hx, flat247 x hx, flat245 x hx, flat260 x hx]
  apply rowEq
  · simp only [rowRule,weights279 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_278.unit)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.unit)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[-30,-3],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.unit))))) (target := row_279.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights279 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_278.three)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.three)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.three)))) (.mul (.lit ⟨[-30,-3],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.three)))) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.three))))) (target := row_279.three) (by decide +kernel) hx))
  · simp only [rowRule,weights279 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_278.five)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.five)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.five)))) (.mul (.lit ⟨[-30,-3],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.five)))) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.five))))) (target := row_279.five) (by decide +kernel) hx))

private theorem weights280 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,2,2,2] 3 z vs = value x (⟨[-1],[50,5]⟩ : Fraction) * z + value x (⟨[10,1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[30,3],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [2,2,2,2,2] + ∑ j : Fin 4, factor (x+7) [2,2,2,2,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat280 (x : ℝ) (hx : 0 ≤ x) : node280 (x+7) = render x row_280 := by
  unfold node280
  rw [flat278 x hx, flat179 x hx, flat277 x hx, flat243 x hx, flat252 x hx, flat247 x hx, flat245 x hx, flat260 x hx]
  apply rowEq
  · simp only [rowRule,weights280 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_278.unit)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.unit)))) (.mul (.lit ⟨[-20,-2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.unit))))) (target := row_280.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights280 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_278.three)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.three)))) (.mul (.lit ⟨[-20,-2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.three)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.three)))) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.three))))) (target := row_280.three) (by decide +kernel) hx))
  · simp only [rowRule,weights280 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_278.five)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.five)))) (.mul (.lit ⟨[-20,-2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.five)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.five)))) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.five))))) (target := row_280.five) (by decide +kernel) hx))

private theorem weights281 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,2,2,2] 0 z vs = value x (⟨[1],[48,5]⟩ : Fraction) * z + value x (⟨[39,4],[48,5]⟩ : Fraction) * vs 0 + value x (⟨[-30,-3],[48,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[48,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[48,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,1,2,2,2] + ∑ j : Fin 4, factor (x+7) [1,1,2,2,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat281 (x : ℝ) (hx : 0 ≤ x) : node281 (x+7) = render x row_281 := by
  unfold node281
  rw [flat274 x hx, flat44 x hx, flat259 x hx, flat172 x hx, flat252 x hx, flat271 x hx, flat245 x hx, flat275 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights281 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_274.unit)) (.mul (.lit ⟨[39,4],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_259.unit)))) (.mul (.lit ⟨[-30,-3],[48,5]⟩) (.mul (.lit row_172.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[20,2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_271.unit)))) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_275.unit))))) (target := row_281.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights281 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_274.three)) (.mul (.lit ⟨[39,4],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_259.three)))) (.mul (.lit ⟨[-30,-3],[48,5]⟩) (.mul (.lit row_172.unit) (.lit row_252.three)))) (.mul (.lit ⟨[20,2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_271.three)))) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_275.three))))) (target := row_281.three) (by decide +kernel) hx))
  · simp only [rowRule,weights281 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_274.five)) (.mul (.lit ⟨[39,4],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_259.five)))) (.mul (.lit ⟨[-30,-3],[48,5]⟩) (.mul (.lit row_172.unit) (.lit row_252.five)))) (.mul (.lit ⟨[20,2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_271.five)))) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_275.five))))) (target := row_281.five) (by decide +kernel) hx))

theorem flat282 (x : ℝ) (hx : 0 ≤ x) : node282 (x+7) = render x row_282 := by
  exact flat281 x hx

private theorem weights283 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,2,1,2] 4 z vs = value x (⟨[1],[49,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[49,5]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[49,5]⟩ : Fraction) * vs 1 + value x (⟨[-30,-3],[49,5]⟩ : Fraction) * vs 2 + value x (⟨[39,4],[49,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [2,2,2,1,2] + ∑ j : Fin 4, factor (x+7) [2,2,2,1,2] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat283 (x : ℝ) (hx : 0 ≤ x) : node283 (x+7) = render x row_283 := by
  unfold node283
  rw [flat282 x hx, flat179 x hx, flat268 x hx, flat243 x hx, flat257 x hx, flat247 x hx, flat194 x hx, flat259 x hx]
  apply rowEq
  · simp only [rowRule,weights283 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_282.unit)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_268.unit)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_257.unit)))) (.mul (.lit ⟨[-30,-3],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_259.unit))))) (target := row_283.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights283 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_282.three)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_268.three)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_257.three)))) (.mul (.lit ⟨[-30,-3],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_247.three)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_259.three))))) (target := row_283.three) (by decide +kernel) hx))
  · simp only [rowRule,weights283 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_282.five)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_268.five)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_257.five)))) (.mul (.lit ⟨[-30,-3],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_247.five)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_259.five))))) (target := row_283.five) (by decide +kernel) hx))

theorem flat284 (x : ℝ) (hx : 0 ≤ x) : node284 (x+7) = render x row_284 := by
  exact flat266 x hx

private theorem weights285 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,2,1,3] 2 z vs = value x (⟨[1],[50,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[-11,-1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,2,2,1,3] + ∑ j : Fin 4, factor (x+7) [2,2,2,1,3] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat285 (x : ℝ) (hx : 0 ≤ x) : node285 (x+7) = render x row_285 := by
  unfold node285
  rw [flat283 x hx, flat179 x hx, flat284 x hx, flat243 x hx, flat251 x hx, flat247 x hx, flat259 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights285 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_283.unit)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_284.unit)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_251.unit)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_259.unit))))) (target := row_285.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights285 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_283.three)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_284.three)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_251.three)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.three)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_259.three))))) (target := row_285.three) (by decide +kernel) hx))
  · simp only [rowRule,weights285 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_283.five)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_284.five)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_251.five)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.five)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_259.five))))) (target := row_285.five) (by decide +kernel) hx))

private theorem weights286 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,2,2,2] 2 z vs = value x (⟨[1],[50,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,2,2,2,2] + ∑ j : Fin 4, factor (x+7) [2,2,2,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat286 (x : ℝ) (hx : 0 ≤ x) : node286 (x+7) = render x row_286 := by
  unfold node286
  rw [flat278 x hx, flat179 x hx, flat277 x hx, flat243 x hx, flat252 x hx, flat247 x hx, flat245 x hx, flat260 x hx]
  apply rowEq
  · simp only [rowRule,weights286 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_278.unit)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.unit)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.unit))))) (target := row_286.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights286 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_278.three)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.three)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.three)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.three)))) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.three))))) (target := row_286.three) (by decide +kernel) hx))
  · simp only [rowRule,weights286 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_278.five)) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_277.five)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_252.five)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_245.unit) (.lit row_247.five)))) (.mul (.lit ⟨[-10,-1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.five))))) (target := row_286.five) (by decide +kernel) hx))

private theorem weights287 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,2,2] 1 z vs = value x (⟨[-1],[47,5]⟩ : Fraction) * z + value x (⟨[9,1],[47,5]⟩ : Fraction) * vs 0 + value x (⟨[29,3],[47,5]⟩ : Fraction) * vs 1 + value x (⟨[-20,-2],[47,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[47,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,1,2,2] + ∑ j : Fin 4, factor (x+7) [1,1,1,2,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat287 (x : ℝ) (hx : 0 ≤ x) : node287 (x+7) = render x row_287 := by
  unfold node287
  rw [flat270 x hx, flat44 x hx, flat272 x hx, flat172 x hx, flat246 x hx, flat176 x hx, flat245 x hx, flat273 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights287 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[47,5]⟩) (.lit row_270.unit)) (.mul (.lit ⟨[9,1],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_272.unit)))) (.mul (.lit ⟨[29,3],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[-20,-2],[47,5]⟩) (.mul (.lit row_245.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[10,1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_273.unit))))) (target := row_287.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights287 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[47,5]⟩) (.lit row_270.three)) (.mul (.lit ⟨[9,1],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_272.three)))) (.mul (.lit ⟨[29,3],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_246.three)))) (.mul (.lit ⟨[-20,-2],[47,5]⟩) (.mul (.lit row_245.unit) (.lit row_176.three)))) (.mul (.lit ⟨[10,1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_273.three))))) (target := row_287.three) (by decide +kernel) hx))
  · simp only [rowRule,weights287 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[47,5]⟩) (.lit row_270.five)) (.mul (.lit ⟨[9,1],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_272.five)))) (.mul (.lit ⟨[29,3],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_246.five)))) (.mul (.lit ⟨[-20,-2],[47,5]⟩) (.mul (.lit row_245.unit) (.lit row_176.five)))) (.mul (.lit ⟨[10,1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_273.five))))) (target := row_287.five) (by decide +kernel) hx))

theorem flat288 (x : ℝ) (hx : 0 ≤ x) : node288 (x+7) = render x row_288 := by
  exact flat258 x hx

private theorem weights289 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,2,1,2] 3 z vs = value x (⟨[-1],[38,4]⟩ : Fraction) * z + value x (⟨[9,1],[38,4]⟩ : Fraction) * vs 0 + value x (⟨[-19,-2],[38,4]⟩ : Fraction) * vs 1 + value x (⟨[28,3],[38,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,2,1,2] + ∑ j : Fin 3, factor (x+7) [1,2,1,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat289 (x : ℝ) (hx : 0 ≤ x) : node289 (x+7) = render x row_289 := by
  unfold node289
  rw [flat44 x hx, flat257 x hx, flat224 x hx, flat194 x hx, flat244 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights289 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_257.unit)))) (.mul (.lit ⟨[-19,-2],[38,4]⟩) (.mul (.lit row_224.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[28,3],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_244.unit))))) (target := row_289.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights289 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_257.three)))) (.mul (.lit ⟨[-19,-2],[38,4]⟩) (.lit qZero))) (.mul (.lit ⟨[28,3],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_244.three))))) (target := row_289.three) (by decide +kernel) hx))
  · simp only [rowRule,weights289 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[38,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[38,4]⟩) (.mul (.lit row_44.unit) (.lit row_257.five)))) (.mul (.lit ⟨[-19,-2],[38,4]⟩) (.lit qZero))) (.mul (.lit ⟨[28,3],[38,4]⟩) (.mul (.lit row_179.unit) (.lit row_244.five))))) (target := row_289.five) (by decide +kernel) hx))

private theorem weights290 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,2,1,2,2] 0 z vs = value x (⟨[1],[48,5]⟩ : Fraction) * z + value x (⟨[39,4],[48,5]⟩ : Fraction) * vs 0 + value x (⟨[-29,-3],[48,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[48,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[48,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,2,1,2,2] + ∑ j : Fin 4, factor (x+7) [1,2,1,2,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat290 (x : ℝ) (hx : 0 ≤ x) : node290 (x+7) = render x row_290 := by
  unfold node290
  rw [flat287 x hx, flat44 x hx, flat288 x hx, flat224 x hx, flat246 x hx, flat244 x hx, flat245 x hx, flat289 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights290 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_287.unit)) (.mul (.lit ⟨[39,4],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_288.unit)))) (.mul (.lit ⟨[-29,-3],[48,5]⟩) (.mul (.lit row_224.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[20,2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_244.unit)))) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_289.unit))))) (target := row_290.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights290 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_287.three)) (.mul (.lit ⟨[39,4],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_288.three)))) (.mul (.lit ⟨[-29,-3],[48,5]⟩) (.mul (.lit row_224.unit) (.lit row_246.three)))) (.mul (.lit ⟨[20,2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_244.three)))) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_289.three))))) (target := row_290.three) (by decide +kernel) hx))
  · simp only [rowRule,weights290 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_287.five)) (.mul (.lit ⟨[39,4],[48,5]⟩) (.mul (.lit row_44.unit) (.lit row_288.five)))) (.mul (.lit ⟨[-29,-3],[48,5]⟩) (.mul (.lit row_224.unit) (.lit row_246.five)))) (.mul (.lit ⟨[20,2],[48,5]⟩) (.mul (.lit row_245.unit) (.lit row_244.five)))) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_289.five))))) (target := row_290.five) (by decide +kernel) hx))

private theorem weights291 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,1,2,2] 4 z vs = value x (⟨[1],[49,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[49,5]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[49,5]⟩ : Fraction) * vs 1 + value x (⟨[-29,-3],[49,5]⟩ : Fraction) * vs 2 + value x (⟨[39,4],[49,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [2,2,1,2,2] + ∑ j : Fin 4, factor (x+7) [2,2,1,2,2] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat291 (x : ℝ) (hx : 0 ≤ x) : node291 (x+7) = render x row_291 := by
  unfold node291
  rw [flat290 x hx, flat179 x hx, flat288 x hx, flat243 x hx, flat246 x hx, flat245 x hx, flat258 x hx]
  apply rowEq
  · simp only [rowRule,weights291 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_290.unit)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_288.unit)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[-29,-3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.unit))))) (target := row_291.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights291 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_290.three)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_288.three)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_246.three)))) (.mul (.lit ⟨[-29,-3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_246.three)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.three))))) (target := row_291.three) (by decide +kernel) hx))
  · simp only [rowRule,weights291 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_290.five)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_288.five)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_246.five)))) (.mul (.lit ⟨[-29,-3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_246.five)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.five))))) (target := row_291.five) (by decide +kernel) hx))

private theorem weights292 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,1,2,3] 1 z vs = value x (⟨[-1],[50,5]⟩ : Fraction) * z + value x (⟨[10,1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[30,3],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[-21,-2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[11,1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,2,1,2,3] + ∑ j : Fin 4, factor (x+7) [2,2,1,2,3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat292 (x : ℝ) (hx : 0 ≤ x) : node292 (x+7) = render x row_292 := by
  unfold node292
  rw [flat291 x hx, flat179 x hx, flat266 x hx, flat243 x hx, flat247 x hx, flat246 x hx, flat265 x hx, flat258 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights292 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_291.unit)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_266.unit)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[-21,-2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[11,1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_258.unit))))) (target := row_292.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights292 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_291.three)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_266.three)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.three)))) (.mul (.lit ⟨[-21,-2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_246.three)))) (.mul (.lit ⟨[11,1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_258.three))))) (target := row_292.three) (by decide +kernel) hx))
  · simp only [rowRule,weights292 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_291.five)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_266.five)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.five)))) (.mul (.lit ⟨[-21,-2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_246.five)))) (.mul (.lit ⟨[11,1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_258.five))))) (target := row_292.five) (by decide +kernel) hx))

private theorem weights293 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,1,2,2] 3 z vs = value x (⟨[-1],[49,5]⟩ : Fraction) * z + value x (⟨[10,1],[49,5]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[49,5]⟩ : Fraction) * vs 1 + value x (⟨[29,3],[49,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[49,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [2,2,1,2,2] + ∑ j : Fin 4, factor (x+7) [2,2,1,2,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat293 (x : ℝ) (hx : 0 ≤ x) : node293 (x+7) = render x row_293 := by
  unfold node293
  rw [flat290 x hx, flat179 x hx, flat288 x hx, flat243 x hx, flat246 x hx, flat245 x hx, flat258 x hx]
  apply rowEq
  · simp only [rowRule,weights293 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[49,5]⟩) (.lit row_290.unit)) (.mul (.lit ⟨[10,1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_288.unit)))) (.mul (.lit ⟨[-20,-2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[29,3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[10,1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.unit))))) (target := row_293.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights293 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[49,5]⟩) (.lit row_290.three)) (.mul (.lit ⟨[10,1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_288.three)))) (.mul (.lit ⟨[-20,-2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_246.three)))) (.mul (.lit ⟨[29,3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_246.three)))) (.mul (.lit ⟨[10,1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.three))))) (target := row_293.three) (by decide +kernel) hx))
  · simp only [rowRule,weights293 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[49,5]⟩) (.lit row_290.five)) (.mul (.lit ⟨[10,1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_288.five)))) (.mul (.lit ⟨[-20,-2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_246.five)))) (.mul (.lit ⟨[29,3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_246.five)))) (.mul (.lit ⟨[10,1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.five))))) (target := row_293.five) (by decide +kernel) hx))

theorem flat294 (x : ℝ) (hx : 0 ≤ x) : node294 (x+7) = render x row_294 := by
  exact flat264 x hx

private theorem weights295 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [2,3] 1 z vs = value x (⟨[-1],[21,2]⟩ : Fraction) * z + value x (⟨[10,1],[21,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,3] + ∑ j : Fin 1, factor (x+7) [2,3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat295 (x : ℝ) (hx : 0 ≤ x) : node295 (x+7) = value x row_295.unit := by
  unfold node295
  rw [flat179 x hx, flat250 x hx]
  simp only [rowRule,weights295 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[21,2]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[21,2]⟩) (.mul (.lit row_179.unit) (.lit row_250.unit))))) (target := row_295.unit) (by decide +kernel) hx))

theorem flat296 (x : ℝ) (hx : 0 ≤ x) : node296 (x+7) = value x row_296.unit := by
  exact flat295 x hx

private theorem weights297 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [2,2,1,3] 3 z vs = value x (⟨[-1],[40,4]⟩ : Fraction) * z + value x (⟨[10,1],[40,4]⟩ : Fraction) * vs 0 + value x (⟨[-20,-2],[40,4]⟩ : Fraction) * vs 1 + value x (⟨[29,3],[40,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [2,2,1,3] + ∑ j : Fin 3, factor (x+7) [2,2,1,3] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat297 (x : ℝ) (hx : 0 ≤ x) : node297 (x+7) = render x row_297 := by
  unfold node297
  rw [flat179 x hx, flat251 x hx, flat243 x hx, flat246 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights297 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_251.unit)))) (.mul (.lit ⟨[-20,-2],[40,4]⟩) (.mul (.lit row_243.unit) (.lit row_243.unit)))) (.mul (.lit ⟨[29,3],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_246.unit))))) (target := row_297.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights297 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_251.three)))) (.mul (.lit ⟨[-20,-2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_246.three))))) (target := row_297.three) (by decide +kernel) hx))
  · simp only [rowRule,weights297 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[40,4]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[40,4]⟩) (.mul (.lit row_179.unit) (.lit row_251.five)))) (.mul (.lit ⟨[-20,-2],[40,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[40,4]⟩) (.mul (.lit row_250.unit) (.lit row_246.five))))) (target := row_297.five) (by decide +kernel) hx))

private theorem weights298 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,1,3,2] 1 z vs = value x (⟨[-1],[50,5]⟩ : Fraction) * z + value x (⟨[10,1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[30,3],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[-21,-2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,2,1,3,2] + ∑ j : Fin 4, factor (x+7) [2,2,1,3,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat298 (x : ℝ) (hx : 0 ≤ x) : node298 (x+7) = render x row_298 := by
  unfold node298
  rw [flat293 x hx, flat179 x hx, flat294 x hx, flat243 x hx, flat248 x hx, flat246 x hx, flat296 x hx, flat297 x hx]
  apply rowEq
  · simp only [rowRule,weights298 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_293.unit)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_294.unit)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_248.unit)))) (.mul (.lit ⟨[-21,-2],[50,5]⟩) (.mul (.lit row_296.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_297.unit))))) (target := row_298.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights298 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_293.three)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_294.three)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_248.three)))) (.mul (.lit ⟨[-21,-2],[50,5]⟩) (.mul (.lit row_296.unit) (.lit row_246.three)))) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_297.three))))) (target := row_298.three) (by decide +kernel) hx))
  · simp only [rowRule,weights298 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_293.five)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_294.five)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_248.five)))) (.mul (.lit ⟨[-21,-2],[50,5]⟩) (.mul (.lit row_296.unit) (.lit row_246.five)))) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_297.five))))) (target := row_298.five) (by decide +kernel) hx))

private theorem weights299 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,2,1,3] 1 z vs = value x (⟨[-1],[50,5]⟩ : Fraction) * z + value x (⟨[10,1],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[30,3],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[-20,-2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[11,1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,2,2,1,3] + ∑ j : Fin 4, factor (x+7) [2,2,2,1,3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat299 (x : ℝ) (hx : 0 ≤ x) : node299 (x+7) = render x row_299 := by
  unfold node299
  rw [flat283 x hx, flat179 x hx, flat284 x hx, flat243 x hx, flat251 x hx, flat247 x hx, flat259 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights299 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_283.unit)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_284.unit)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_251.unit)))) (.mul (.lit ⟨[-20,-2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[11,1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_259.unit))))) (target := row_299.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights299 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_283.three)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_284.three)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_251.three)))) (.mul (.lit ⟨[-20,-2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.three)))) (.mul (.lit ⟨[11,1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_259.three))))) (target := row_299.three) (by decide +kernel) hx))
  · simp only [rowRule,weights299 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[50,5]⟩) (.lit row_283.five)) (.mul (.lit ⟨[10,1],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_284.five)))) (.mul (.lit ⟨[30,3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_251.five)))) (.mul (.lit ⟨[-20,-2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.five)))) (.mul (.lit ⟨[11,1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_259.five))))) (target := row_299.five) (by decide +kernel) hx))

private theorem weights300 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,1,2,2,2] 4 z vs = value x (⟨[1],[49,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[49,5]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[49,5]⟩ : Fraction) * vs 1 + value x (⟨[-29,-3],[49,5]⟩ : Fraction) * vs 2 + value x (⟨[39,4],[49,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [2,1,2,2,2] + ∑ j : Fin 4, factor (x+7) [2,1,2,2,2] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat300 (x : ℝ) (hx : 0 ≤ x) : node300 (x+7) = render x row_300 := by
  unfold node300
  rw [flat281 x hx, flat179 x hx, flat259 x hx, flat194 x hx, flat252 x hx, flat249 x hx, flat245 x hx, flat267 x hx]
  apply rowEq
  · simp only [rowRule,weights300 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_281.unit)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_259.unit)))) (.mul (.lit ⟨[19,2],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[-29,-3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_249.unit)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_267.unit))))) (target := row_300.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights300 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_281.three)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_259.three)))) (.mul (.lit ⟨[19,2],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_252.three)))) (.mul (.lit ⟨[-29,-3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_249.three)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_267.three))))) (target := row_300.three) (by decide +kernel) hx))
  · simp only [rowRule,weights300 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_281.five)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_259.five)))) (.mul (.lit ⟨[19,2],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_252.five)))) (.mul (.lit ⟨[-29,-3],[49,5]⟩) (.mul (.lit row_245.unit) (.lit row_249.five)))) (.mul (.lit ⟨[39,4],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_267.five))))) (target := row_300.five) (by decide +kernel) hx))

private theorem weights301 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,2,3] 0 z vs = value x (⟨[1],[31,3]⟩ : Fraction) * z + value x (⟨[21,2],[31,3]⟩ : Fraction) * vs 0 + value x (⟨[-11,-1],[31,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,2,3] + ∑ j : Fin 2, factor (x+7) [2,2,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat301 (x : ℝ) (hx : 0 ≤ x) : node301 (x+7) = render x row_301 := by
  unfold node301
  rw [flat247 x hx, flat179 x hx, flat265 x hx, flat243 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights301 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[31,3]⟩) (.lit row_247.unit)) (.mul (.lit ⟨[21,2],[31,3]⟩) (.mul (.lit row_179.unit) (.lit row_265.unit)))) (.mul (.lit ⟨[-11,-1],[31,3]⟩) (.mul (.lit row_243.unit) (.lit row_250.unit))))) (target := row_301.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights301 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[31,3]⟩) (.lit row_247.three)) (.mul (.lit ⟨[21,2],[31,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-11,-1],[31,3]⟩) (.lit qZero)))) (target := row_301.three) (by decide +kernel) hx))
  · simp only [rowRule,weights301 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[31,3]⟩) (.lit row_247.five)) (.mul (.lit ⟨[21,2],[31,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-11,-1],[31,3]⟩) (.lit qZero)))) (target := row_301.five) (by decide +kernel) hx))

private theorem weights302 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,1,2,2,3] 0 z vs = value x (⟨[1],[50,5]⟩ : Fraction) * z + value x (⟨[40,4],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[-31,-3],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[21,2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[-11,-1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,1,2,2,3] + ∑ j : Fin 4, factor (x+7) [2,1,2,2,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat302 (x : ℝ) (hx : 0 ≤ x) : node302 (x+7) = render x row_302 := by
  unfold node302
  rw [flat300 x hx, flat179 x hx, flat260 x hx, flat194 x hx, flat301 x hx, flat249 x hx, flat265 x hx, flat267 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights302 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_300.unit)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.unit)))) (.mul (.lit ⟨[-31,-3],[50,5]⟩) (.mul (.lit row_194.unit) (.lit row_301.unit)))) (.mul (.lit ⟨[21,2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_249.unit)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_267.unit))))) (target := row_302.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights302 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_300.three)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.three)))) (.mul (.lit ⟨[-31,-3],[50,5]⟩) (.mul (.lit row_194.unit) (.lit row_301.three)))) (.mul (.lit ⟨[21,2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_249.three)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_267.three))))) (target := row_302.three) (by decide +kernel) hx))
  · simp only [rowRule,weights302 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_300.five)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_260.five)))) (.mul (.lit ⟨[-31,-3],[50,5]⟩) (.mul (.lit row_194.unit) (.lit row_301.five)))) (.mul (.lit ⟨[21,2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_249.five)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_267.five))))) (target := row_302.five) (by decide +kernel) hx))

private theorem weights303 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,1,2] 2 z vs = value x (⟨[1],[46,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[46,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[46,5]⟩ : Fraction) * vs 1 + value x (⟨[19,2],[46,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[46,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1,1,2] + ∑ j : Fin 4, factor (x+7) [1,1,1,1,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat303 (x : ℝ) (hx : 0 ≤ x) : node303 (x+7) = render x row_303 := by
  unfold node303
  rw [flat208 x hx, flat44 x hx, flat269 x hx, flat172 x hx, flat230 x hx, flat176 x hx, flat194 x hx, flat189 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights303 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[46,5]⟩) (.lit row_208.unit)) (.mul (.lit ⟨[-9,-1],[46,5]⟩) (.mul (.lit row_44.unit) (.lit row_269.unit)))) (.mul (.lit ⟨[18,2],[46,5]⟩) (.mul (.lit row_172.unit) (.lit row_230.unit)))) (.mul (.lit ⟨[19,2],[46,5]⟩) (.mul (.lit row_194.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[-10,-1],[46,5]⟩) (.mul (.lit row_179.unit) (.lit row_189.unit))))) (target := row_303.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights303 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[46,5]⟩) (.lit row_208.three)) (.mul (.lit ⟨[-9,-1],[46,5]⟩) (.mul (.lit row_44.unit) (.lit row_269.three)))) (.mul (.lit ⟨[18,2],[46,5]⟩) (.mul (.lit row_172.unit) (.lit row_230.three)))) (.mul (.lit ⟨[19,2],[46,5]⟩) (.mul (.lit row_194.unit) (.lit row_176.three)))) (.mul (.lit ⟨[-10,-1],[46,5]⟩) (.mul (.lit row_179.unit) (.lit row_189.three))))) (target := row_303.three) (by decide +kernel) hx))
  · simp only [rowRule,weights303 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[46,5]⟩) (.lit row_208.five)) (.mul (.lit ⟨[-9,-1],[46,5]⟩) (.mul (.lit row_44.unit) (.lit row_269.five)))) (.mul (.lit ⟨[18,2],[46,5]⟩) (.mul (.lit row_172.unit) (.lit row_230.five)))) (.mul (.lit ⟨[19,2],[46,5]⟩) (.mul (.lit row_194.unit) (.lit row_176.five)))) (.mul (.lit ⟨[-10,-1],[46,5]⟩) (.mul (.lit row_179.unit) (.lit row_189.five))))) (target := row_303.five) (by decide +kernel) hx))

theorem flat304 (x : ℝ) (hx : 0 ≤ x) : node304 (x+7) = render x row_304 := by
  exact flat272 x hx

private theorem weights305 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,1,2] 2 z vs = value x (⟨[1],[37,4]⟩ : Fraction) * z + value x (⟨[-9,-1],[37,4]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[37,4]⟩ : Fraction) * vs 1 + value x (⟨[10,1],[37,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1,2] + ∑ j : Fin 3, factor (x+7) [1,1,1,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat305 (x : ℝ) (hx : 0 ≤ x) : node305 (x+7) = render x row_305 := by
  unfold node305
  rw [flat44 x hx, flat230 x hx, flat172 x hx, flat194 x hx, flat176 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights305 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.unit)))) (.mul (.lit ⟨[18,2],[37,4]⟩) (.mul (.lit row_172.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[10,1],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.unit))))) (target := row_305.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights305 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.three)))) (.mul (.lit ⟨[18,2],[37,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.three))))) (target := row_305.three) (by decide +kernel) hx))
  · simp only [rowRule,weights305 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[37,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-9,-1],[37,4]⟩) (.mul (.lit row_44.unit) (.lit row_230.five)))) (.mul (.lit ⟨[18,2],[37,4]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[37,4]⟩) (.mul (.lit row_179.unit) (.lit row_176.five))))) (target := row_305.five) (by decide +kernel) hx))

private theorem weights306 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,2,1,2] 0 z vs = value x (⟨[1],[47,5]⟩ : Fraction) * z + value x (⟨[38,4],[47,5]⟩ : Fraction) * vs 0 + value x (⟨[-29,-3],[47,5]⟩ : Fraction) * vs 1 + value x (⟨[19,2],[47,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[47,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,1,2,1,2] + ∑ j : Fin 4, factor (x+7) [1,1,2,1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat306 (x : ℝ) (hx : 0 ≤ x) : node306 (x+7) = render x row_306 := by
  unfold node306
  rw [flat303 x hx, flat44 x hx, flat304 x hx, flat172 x hx, flat257 x hx, flat271 x hx, flat194 x hx, flat305 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights306 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[47,5]⟩) (.lit row_303.unit)) (.mul (.lit ⟨[38,4],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_304.unit)))) (.mul (.lit ⟨[-29,-3],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_257.unit)))) (.mul (.lit ⟨[19,2],[47,5]⟩) (.mul (.lit row_194.unit) (.lit row_271.unit)))) (.mul (.lit ⟨[-10,-1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_305.unit))))) (target := row_306.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights306 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[47,5]⟩) (.lit row_303.three)) (.mul (.lit ⟨[38,4],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_304.three)))) (.mul (.lit ⟨[-29,-3],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_257.three)))) (.mul (.lit ⟨[19,2],[47,5]⟩) (.mul (.lit row_194.unit) (.lit row_271.three)))) (.mul (.lit ⟨[-10,-1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_305.three))))) (target := row_306.three) (by decide +kernel) hx))
  · simp only [rowRule,weights306 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[47,5]⟩) (.lit row_303.five)) (.mul (.lit ⟨[38,4],[47,5]⟩) (.mul (.lit row_44.unit) (.lit row_304.five)))) (.mul (.lit ⟨[-29,-3],[47,5]⟩) (.mul (.lit row_172.unit) (.lit row_257.five)))) (.mul (.lit ⟨[19,2],[47,5]⟩) (.mul (.lit row_194.unit) (.lit row_271.five)))) (.mul (.lit ⟨[-10,-1],[47,5]⟩) (.mul (.lit row_179.unit) (.lit row_305.five))))) (target := row_306.five) (by decide +kernel) hx))

private theorem weights307 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,1,2,1,2] 4 z vs = value x (⟨[1],[48,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[48,5]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[48,5]⟩ : Fraction) * vs 1 + value x (⟨[-29,-3],[48,5]⟩ : Fraction) * vs 2 + value x (⟨[38,4],[48,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [2,1,2,1,2] + ∑ j : Fin 4, factor (x+7) [2,1,2,1,2] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat307 (x : ℝ) (hx : 0 ≤ x) : node307 (x+7) = render x row_307 := by
  unfold node307
  rw [flat306 x hx, flat179 x hx, flat304 x hx, flat194 x hx, flat257 x hx, flat249 x hx, flat272 x hx]
  apply rowEq
  · simp only [rowRule,weights307 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_306.unit)) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_304.unit)))) (.mul (.lit ⟨[19,2],[48,5]⟩) (.mul (.lit row_194.unit) (.lit row_257.unit)))) (.mul (.lit ⟨[-29,-3],[48,5]⟩) (.mul (.lit row_194.unit) (.lit row_249.unit)))) (.mul (.lit ⟨[38,4],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_272.unit))))) (target := row_307.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights307 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_306.three)) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_304.three)))) (.mul (.lit ⟨[19,2],[48,5]⟩) (.mul (.lit row_194.unit) (.lit row_257.three)))) (.mul (.lit ⟨[-29,-3],[48,5]⟩) (.mul (.lit row_194.unit) (.lit row_249.three)))) (.mul (.lit ⟨[38,4],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_272.three))))) (target := row_307.three) (by decide +kernel) hx))
  · simp only [rowRule,weights307 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[48,5]⟩) (.lit row_306.five)) (.mul (.lit ⟨[-10,-1],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_304.five)))) (.mul (.lit ⟨[19,2],[48,5]⟩) (.mul (.lit row_194.unit) (.lit row_257.five)))) (.mul (.lit ⟨[-29,-3],[48,5]⟩) (.mul (.lit row_194.unit) (.lit row_249.five)))) (.mul (.lit ⟨[38,4],[48,5]⟩) (.mul (.lit row_179.unit) (.lit row_272.five))))) (target := row_307.five) (by decide +kernel) hx))

private theorem weights308 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,1,2,1,3] 2 z vs = value x (⟨[1],[49,5]⟩ : Fraction) * z + value x (⟨[-10,-1],[49,5]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[49,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[49,5]⟩ : Fraction) * vs 2 + value x (⟨[-11,-1],[49,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,1,2,1,3] + ∑ j : Fin 4, factor (x+7) [2,1,2,1,3] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat308 (x : ℝ) (hx : 0 ≤ x) : node308 (x+7) = render x row_308 := by
  unfold node308
  rw [flat307 x hx, flat179 x hx, flat258 x hx, flat194 x hx, flat251 x hx, flat249 x hx, flat243 x hx, flat272 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights308 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_307.unit)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.unit)))) (.mul (.lit ⟨[19,2],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_251.unit)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_249.unit)))) (.mul (.lit ⟨[-11,-1],[49,5]⟩) (.mul (.lit row_250.unit) (.lit row_272.unit))))) (target := row_308.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights308 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_307.three)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.three)))) (.mul (.lit ⟨[19,2],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_251.three)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_249.three)))) (.mul (.lit ⟨[-11,-1],[49,5]⟩) (.mul (.lit row_250.unit) (.lit row_272.three))))) (target := row_308.three) (by decide +kernel) hx))
  · simp only [rowRule,weights308 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[49,5]⟩) (.lit row_307.five)) (.mul (.lit ⟨[-10,-1],[49,5]⟩) (.mul (.lit row_179.unit) (.lit row_258.five)))) (.mul (.lit ⟨[19,2],[49,5]⟩) (.mul (.lit row_194.unit) (.lit row_251.five)))) (.mul (.lit ⟨[20,2],[49,5]⟩) (.mul (.lit row_243.unit) (.lit row_249.five)))) (.mul (.lit ⟨[-11,-1],[49,5]⟩) (.mul (.lit row_250.unit) (.lit row_272.five))))) (target := row_308.five) (by decide +kernel) hx))

private theorem weights309 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [3,1,3] 2 z vs = value x (⟨[1],[31,3]⟩ : Fraction) * z + value x (⟨[-11,-1],[31,3]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[31,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [3,1,3] + ∑ j : Fin 2, factor (x+7) [3,1,3] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat309 (x : ℝ) (hx : 0 ≤ x) : node309 (x+7) = render x row_309 := by
  unfold node309
  rw [flat251 x hx, flat250 x hx, flat243 x hx, flat245 x hx]
  apply rowEq
  · simp only [rowRule,weights309 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[31,3]⟩) (.lit row_251.unit)) (.mul (.lit ⟨[-11,-1],[31,3]⟩) (.mul (.lit row_250.unit) (.lit row_243.unit)))) (.mul (.lit ⟨[20,2],[31,3]⟩) (.mul (.lit row_245.unit) (.lit row_250.unit))))) (target := row_309.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights309 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[31,3]⟩) (.lit row_251.three)) (.mul (.lit ⟨[-11,-1],[31,3]⟩) (.lit qZero))) (.mul (.lit ⟨[20,2],[31,3]⟩) (.lit qZero)))) (target := row_309.three) (by decide +kernel) hx))
  · simp only [rowRule,weights309 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[31,3]⟩) (.lit row_251.five)) (.mul (.lit ⟨[-11,-1],[31,3]⟩) (.lit qZero))) (.mul (.lit ⟨[20,2],[31,3]⟩) (.lit qZero)))) (target := row_309.five) (by decide +kernel) hx))

theorem flat310 (x : ℝ) (hx : 0 ≤ x) : node310 (x+7) = render x row_310 := by
  exact flat309 x hx

private theorem weights311 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,1,3] 2 z vs = value x (⟨[1],[30,3]⟩ : Fraction) * z + value x (⟨[-10,-1],[30,3]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[30,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,1,3] + ∑ j : Fin 2, factor (x+7) [2,1,3] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat311 (x : ℝ) (hx : 0 ≤ x) : node311 (x+7) = render x row_311 := by
  unfold node311
  rw [flat249 x hx, flat179 x hx, flat243 x hx, flat194 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights311 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_249.unit)) (.mul (.lit ⟨[-10,-1],[30,3]⟩) (.mul (.lit row_179.unit) (.lit row_243.unit)))) (.mul (.lit ⟨[19,2],[30,3]⟩) (.mul (.lit row_194.unit) (.lit row_250.unit))))) (target := row_311.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights311 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_249.three)) (.mul (.lit ⟨[-10,-1],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[19,2],[30,3]⟩) (.lit qZero)))) (target := row_311.three) (by decide +kernel) hx))
  · simp only [rowRule,weights311 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_249.five)) (.mul (.lit ⟨[-10,-1],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[19,2],[30,3]⟩) (.lit qZero)))) (target := row_311.five) (by decide +kernel) hx))

private theorem weights312 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,1,3,1,3] 0 z vs = value x (⟨[1],[50,5]⟩ : Fraction) * z + value x (⟨[40,4],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[-31,-3],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[20,2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[-11,-1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,1,3,1,3] + ∑ j : Fin 4, factor (x+7) [2,1,3,1,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat312 (x : ℝ) (hx : 0 ≤ x) : node312 (x+7) = render x row_312 := by
  unfold node312
  rw [flat308 x hx, flat179 x hx, flat264 x hx, flat194 x hx, flat310 x hx, flat311 x hx, flat243 x hx, flat262 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights312 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_308.unit)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_264.unit)))) (.mul (.lit ⟨[-31,-3],[50,5]⟩) (.mul (.lit row_194.unit) (.lit row_310.unit)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_311.unit)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_262.unit))))) (target := row_312.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights312 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_308.three)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_264.three)))) (.mul (.lit ⟨[-31,-3],[50,5]⟩) (.mul (.lit row_194.unit) (.lit row_310.three)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_311.three)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_262.three))))) (target := row_312.three) (by decide +kernel) hx))
  · simp only [rowRule,weights312 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_308.five)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_264.five)))) (.mul (.lit ⟨[-31,-3],[50,5]⟩) (.mul (.lit row_194.unit) (.lit row_310.five)))) (.mul (.lit ⟨[20,2],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_311.five)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_262.five))))) (target := row_312.five) (by decide +kernel) hx))

private theorem weights313 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [2,2,1,2,3] 0 z vs = value x (⟨[1],[50,5]⟩ : Fraction) * z + value x (⟨[40,4],[50,5]⟩ : Fraction) * vs 0 + value x (⟨[-30,-3],[50,5]⟩ : Fraction) * vs 1 + value x (⟨[21,2],[50,5]⟩ : Fraction) * vs 2 + value x (⟨[-11,-1],[50,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,2,1,2,3] + ∑ j : Fin 4, factor (x+7) [2,2,1,2,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat313 (x : ℝ) (hx : 0 ≤ x) : node313 (x+7) = render x row_313 := by
  unfold node313
  rw [flat291 x hx, flat179 x hx, flat266 x hx, flat243 x hx, flat247 x hx, flat246 x hx, flat265 x hx, flat258 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights313 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_291.unit)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_266.unit)))) (.mul (.lit ⟨[-30,-3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.unit)))) (.mul (.lit ⟨[21,2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_246.unit)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_258.unit))))) (target := row_313.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights313 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_291.three)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_266.three)))) (.mul (.lit ⟨[-30,-3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.three)))) (.mul (.lit ⟨[21,2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_246.three)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_258.three))))) (target := row_313.three) (by decide +kernel) hx))
  · simp only [rowRule,weights313 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[50,5]⟩) (.lit row_291.five)) (.mul (.lit ⟨[40,4],[50,5]⟩) (.mul (.lit row_179.unit) (.lit row_266.five)))) (.mul (.lit ⟨[-30,-3],[50,5]⟩) (.mul (.lit row_243.unit) (.lit row_247.five)))) (.mul (.lit ⟨[21,2],[50,5]⟩) (.mul (.lit row_265.unit) (.lit row_246.five)))) (.mul (.lit ⟨[-11,-1],[50,5]⟩) (.mul (.lit row_250.unit) (.lit row_258.five))))) (target := row_313.five) (by decide +kernel) hx))

end A181199.CertifiedPathOracle
