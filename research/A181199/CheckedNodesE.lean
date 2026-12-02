import CheckedNodesD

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

private theorem weights200 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,0,1] 2 z vs = value x (⟨[1],[25,3]⟩ : Fraction) * z + value x (⟨[-8,-1],[25,3]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[25,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,1] + ∑ j : Fin 2, factor (x+7) [0,0,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat200 (x : ℝ) (hx : 0 ≤ x) : node200 (x+7) = render x row_200 := by
  unfold node200
  rw [flat40 x hx, flat32 x hx, flat123 x hx, flat35 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights200 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_40.unit)) (.mul (.lit ⟨[-8,-1],[25,3]⟩) (.mul (.lit row_32.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[16,2],[25,3]⟩) (.mul (.lit row_35.unit) (.lit row_44.unit))))) (target := row_200.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights200 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_40.three)) (.mul (.lit ⟨[-8,-1],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[16,2],[25,3]⟩) (.lit qZero)))) (target := row_200.three) (by decide +kernel) hx))
  · simp only [rowRule,weights200 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[25,3]⟩) (.lit row_40.five)) (.mul (.lit ⟨[-8,-1],[25,3]⟩) (.lit qZero))) (.mul (.lit ⟨[16,2],[25,3]⟩) (.lit qZero)))) (target := row_200.five) (by decide +kernel) hx))

private theorem weights201 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,1,1] 0 z vs = value x (⟨[1],[34,4]⟩ : Fraction) * z + value x (⟨[26,3],[34,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[34,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[34,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,0,1,1] + ∑ j : Fin 3, factor (x+7) [0,0,1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat201 (x : ℝ) (hx : 0 ≤ x) : node201 (x+7) = render x row_201 := by
  unfold node201
  rw [flat32 x hx, flat175 x hx, flat35 x hx, flat174 x hx, flat200 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights201 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[26,3],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[-18,-2],[34,4]⟩) (.mul (.lit row_35.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[9,1],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_200.unit))))) (target := row_201.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights201 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[26,3],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_175.three)))) (.mul (.lit ⟨[-18,-2],[34,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_200.three))))) (target := row_201.three) (by decide +kernel) hx))
  · simp only [rowRule,weights201 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[26,3],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_175.five)))) (.mul (.lit ⟨[-18,-2],[34,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_200.five))))) (target := row_201.five) (by decide +kernel) hx))

private theorem weights202 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,0,1] 3 z vs = value x (⟨[-1],[33,4]⟩ : Fraction) * z + value x (⟨[8,1],[33,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[33,4]⟩ : Fraction) * vs 1 + value x (⟨[24,3],[33,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,0,1] + ∑ j : Fin 3, factor (x+7) [0,0,0,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat202 (x : ℝ) (hx : 0 ≤ x) : node202 (x+7) = render x row_202 := by
  unfold node202
  rw [flat32 x hx, flat159 x hx, flat35 x hx, flat123 x hx, flat40 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights202 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.unit)))) (.mul (.lit ⟨[-16,-2],[33,4]⟩) (.mul (.lit row_35.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[24,3],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.unit))))) (target := row_202.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights202 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.three)))) (.mul (.lit ⟨[-16,-2],[33,4]⟩) (.lit qZero))) (.mul (.lit ⟨[24,3],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.three))))) (target := row_202.three) (by decide +kernel) hx))
  · simp only [rowRule,weights202 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.five)))) (.mul (.lit ⟨[-16,-2],[33,4]⟩) (.lit qZero))) (.mul (.lit ⟨[24,3],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.five))))) (target := row_202.five) (by decide +kernel) hx))

private theorem weights203 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,1,1] 2 z vs = value x (⟨[1],[42,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[42,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[42,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[42,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[42,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0,1,1] + ∑ j : Fin 4, factor (x+7) [0,0,0,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat203 (x : ℝ) (hx : 0 ≤ x) : node203 (x+7) = render x row_203 := by
  unfold node203
  rw [flat199 x hx, flat32 x hx, flat201 x hx, flat35 x hx, flat175 x hx, flat40 x hx, flat174 x hx, flat202 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights203 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[42,5]⟩) (.lit row_199.unit)) (.mul (.lit ⟨[-8,-1],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_201.unit)))) (.mul (.lit ⟨[16,2],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[18,2],[42,5]⟩) (.mul (.lit row_174.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[-9,-1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_202.unit))))) (target := row_203.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights203 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[42,5]⟩) (.lit row_199.three)) (.mul (.lit ⟨[-8,-1],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_201.three)))) (.mul (.lit ⟨[16,2],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_175.three)))) (.mul (.lit ⟨[18,2],[42,5]⟩) (.mul (.lit row_174.unit) (.lit row_40.three)))) (.mul (.lit ⟨[-9,-1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_202.three))))) (target := row_203.three) (by decide +kernel) hx))
  · simp only [rowRule,weights203 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[42,5]⟩) (.lit row_199.five)) (.mul (.lit ⟨[-8,-1],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_201.five)))) (.mul (.lit ⟨[16,2],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_175.five)))) (.mul (.lit ⟨[18,2],[42,5]⟩) (.mul (.lit row_174.unit) (.lit row_40.five)))) (.mul (.lit ⟨[-9,-1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_202.five))))) (target := row_203.five) (by decide +kernel) hx))

private theorem weights204 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,1,1] 3 z vs = value x (⟨[-1],[34,4]⟩ : Fraction) * z + value x (⟨[8,1],[34,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[34,4]⟩ : Fraction) * vs 1 + value x (⟨[25,3],[34,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,1,1] + ∑ j : Fin 3, factor (x+7) [0,0,1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat204 (x : ℝ) (hx : 0 ≤ x) : node204 (x+7) = render x row_204 := by
  unfold node204
  rw [flat32 x hx, flat175 x hx, flat35 x hx, flat174 x hx, flat200 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights204 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[-16,-2],[34,4]⟩) (.mul (.lit row_35.unit) (.lit row_174.unit)))) (.mul (.lit ⟨[25,3],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_200.unit))))) (target := row_204.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights204 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_175.three)))) (.mul (.lit ⟨[-16,-2],[34,4]⟩) (.lit qZero))) (.mul (.lit ⟨[25,3],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_200.three))))) (target := row_204.three) (by decide +kernel) hx))
  · simp only [rowRule,weights204 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_175.five)))) (.mul (.lit ⟨[-16,-2],[34,4]⟩) (.lit qZero))) (.mul (.lit ⟨[25,3],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_200.five))))) (target := row_204.five) (by decide +kernel) hx))

private theorem weights205 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,1,1,1] 1 z vs = value x (⟨[-1],[43,5]⟩ : Fraction) * z + value x (⟨[8,1],[43,5]⟩ : Fraction) * vs 0 + value x (⟨[27,3],[43,5]⟩ : Fraction) * vs 1 + value x (⟨[-18,-2],[43,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[43,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,1,1,1] + ∑ j : Fin 4, factor (x+7) [0,0,1,1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat205 (x : ℝ) (hx : 0 ≤ x) : node205 (x+7) = render x row_205 := by
  unfold node205
  rw [flat203 x hx, flat32 x hx, flat188 x hx, flat35 x hx, flat181 x hx, flat200 x hx, flat174 x hx, flat204 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights205 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[43,5]⟩) (.lit row_203.unit)) (.mul (.lit ⟨[8,1],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_188.unit)))) (.mul (.lit ⟨[27,3],[43,5]⟩) (.mul (.lit row_35.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[-18,-2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_200.unit)))) (.mul (.lit ⟨[9,1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_204.unit))))) (target := row_205.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights205 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[43,5]⟩) (.lit row_203.three)) (.mul (.lit ⟨[8,1],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_188.three)))) (.mul (.lit ⟨[27,3],[43,5]⟩) (.mul (.lit row_35.unit) (.lit row_181.three)))) (.mul (.lit ⟨[-18,-2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_200.three)))) (.mul (.lit ⟨[9,1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_204.three))))) (target := row_205.three) (by decide +kernel) hx))
  · simp only [rowRule,weights205 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[43,5]⟩) (.lit row_203.five)) (.mul (.lit ⟨[8,1],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_188.five)))) (.mul (.lit ⟨[27,3],[43,5]⟩) (.mul (.lit row_35.unit) (.lit row_181.five)))) (.mul (.lit ⟨[-18,-2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_200.five)))) (.mul (.lit ⟨[9,1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_204.five))))) (target := row_205.five) (by decide +kernel) hx))

theorem flat206 (x : ℝ) (hx : 0 ≤ x) : node206 (x+7) = render x row_206 := by
  exact flat189 x hx

private theorem weights207 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,1,1,1,1] 0 z vs = value x (⟨[1],[44,5]⟩ : Fraction) * z + value x (⟨[36,4],[44,5]⟩ : Fraction) * vs 0 + value x (⟨[-27,-3],[44,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[44,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[44,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,1,1,1,1] + ∑ j : Fin 4, factor (x+7) [0,1,1,1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat207 (x : ℝ) (hx : 0 ≤ x) : node207 (x+7) = render x row_207 := by
  unfold node207
  rw [flat205 x hx, flat32 x hx, flat206 x hx, flat153 x hx, flat181 x hx, flat182 x hx, flat174 x hx, flat183 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights207 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_205.unit)) (.mul (.lit ⟨[36,4],[44,5]⟩) (.mul (.lit row_32.unit) (.lit row_206.unit)))) (.mul (.lit ⟨[-27,-3],[44,5]⟩) (.mul (.lit row_153.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_182.unit)))) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_183.unit))))) (target := row_207.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights207 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_205.three)) (.mul (.lit ⟨[36,4],[44,5]⟩) (.mul (.lit row_32.unit) (.lit row_206.three)))) (.mul (.lit ⟨[-27,-3],[44,5]⟩) (.mul (.lit row_153.unit) (.lit row_181.three)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_182.three)))) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_183.three))))) (target := row_207.three) (by decide +kernel) hx))
  · simp only [rowRule,weights207 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_205.five)) (.mul (.lit ⟨[36,4],[44,5]⟩) (.mul (.lit row_32.unit) (.lit row_206.five)))) (.mul (.lit ⟨[-27,-3],[44,5]⟩) (.mul (.lit row_153.unit) (.lit row_181.five)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_182.five)))) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_183.five))))) (target := row_207.five) (by decide +kernel) hx))

private theorem weights208 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,1,1] 4 z vs = value x (⟨[1],[45,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[-27,-3],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[36,4],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [1,1,1,1,1] + ∑ j : Fin 4, factor (x+7) [1,1,1,1,1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat208 (x : ℝ) (hx : 0 ≤ x) : node208 (x+7) = render x row_208 := by
  unfold node208
  rw [flat207 x hx, flat44 x hx, flat206 x hx, flat172 x hx, flat181 x hx, flat176 x hx, flat174 x hx, flat189 x hx]
  apply rowEq
  · simp only [rowRule,weights208 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_207.unit)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.unit)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[-27,-3],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.unit))))) (target := row_208.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights208 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_207.three)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.three)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.three)))) (.mul (.lit ⟨[-27,-3],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.three)))) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.three))))) (target := row_208.three) (by decide +kernel) hx))
  · simp only [rowRule,weights208 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_207.five)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.five)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.five)))) (.mul (.lit ⟨[-27,-3],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.five)))) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.five))))) (target := row_208.five) (by decide +kernel) hx))

private theorem weights209 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,1,1] 3 z vs = value x (⟨[-1],[45,5]⟩ : Fraction) * z + value x (⟨[9,1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[27,3],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,1,1,1] + ∑ j : Fin 4, factor (x+7) [1,1,1,1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat209 (x : ℝ) (hx : 0 ≤ x) : node209 (x+7) = render x row_209 := by
  unfold node209
  rw [flat207 x hx, flat44 x hx, flat206 x hx, flat172 x hx, flat181 x hx, flat176 x hx, flat174 x hx, flat189 x hx]
  apply rowEq
  · simp only [rowRule,weights209 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_207.unit)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.unit)))) (.mul (.lit ⟨[-18,-2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.unit))))) (target := row_209.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights209 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_207.three)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.three)))) (.mul (.lit ⟨[-18,-2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.three)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.three)))) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.three))))) (target := row_209.three) (by decide +kernel) hx))
  · simp only [rowRule,weights209 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_207.five)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.five)))) (.mul (.lit ⟨[-18,-2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.five)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.five)))) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.five))))) (target := row_209.five) (by decide +kernel) hx))

private theorem weights210 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,1,1,1] 0 z vs = value x (⟨[1],[43,5]⟩ : Fraction) * z + value x (⟨[35,4],[43,5]⟩ : Fraction) * vs 0 + value x (⟨[-27,-3],[43,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[43,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[43,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,0,1,1,1] + ∑ j : Fin 4, factor (x+7) [0,0,1,1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat210 (x : ℝ) (hx : 0 ≤ x) : node210 (x+7) = render x row_210 := by
  unfold node210
  rw [flat203 x hx, flat32 x hx, flat188 x hx, flat35 x hx, flat181 x hx, flat200 x hx, flat174 x hx, flat204 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights210 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_203.unit)) (.mul (.lit ⟨[35,4],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_188.unit)))) (.mul (.lit ⟨[-27,-3],[43,5]⟩) (.mul (.lit row_35.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[18,2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_200.unit)))) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_204.unit))))) (target := row_210.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights210 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_203.three)) (.mul (.lit ⟨[35,4],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_188.three)))) (.mul (.lit ⟨[-27,-3],[43,5]⟩) (.mul (.lit row_35.unit) (.lit row_181.three)))) (.mul (.lit ⟨[18,2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_200.three)))) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_204.three))))) (target := row_210.three) (by decide +kernel) hx))
  · simp only [rowRule,weights210 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_203.five)) (.mul (.lit ⟨[35,4],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_188.five)))) (.mul (.lit ⟨[-27,-3],[43,5]⟩) (.mul (.lit row_35.unit) (.lit row_181.five)))) (.mul (.lit ⟨[18,2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_200.five)))) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_204.five))))) (target := row_210.five) (by decide +kernel) hx))

theorem flat211 (x : ℝ) (hx : 0 ≤ x) : node211 (x+7) = render x row_211 := by
  exact flat210 x hx

private theorem weights212 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,0,1] 4 z vs = value x (⟨[1],[44,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[44,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[44,5]⟩ : Fraction) * vs 1 + value x (⟨[-27,-3],[44,5]⟩ : Fraction) * vs 2 + value x (⟨[35,4],[44,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [1,1,1,0,1] + ∑ j : Fin 4, factor (x+7) [1,1,1,0,1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat212 (x : ℝ) (hx : 0 ≤ x) : node212 (x+7) = render x row_212 := by
  unfold node212
  rw [flat211 x hx, flat44 x hx, flat197 x hx, flat172 x hx, flat186 x hx, flat176 x hx, flat123 x hx, flat188 x hx]
  apply rowEq
  · simp only [rowRule,weights212 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_211.unit)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_197.unit)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_186.unit)))) (.mul (.lit ⟨[-27,-3],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_188.unit))))) (target := row_212.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights212 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_211.three)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_197.three)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_186.three)))) (.mul (.lit ⟨[-27,-3],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_176.three)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_188.three))))) (target := row_212.three) (by decide +kernel) hx))
  · simp only [rowRule,weights212 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_211.five)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_197.five)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_186.five)))) (.mul (.lit ⟨[-27,-3],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_176.five)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_188.five))))) (target := row_212.five) (by decide +kernel) hx))

theorem flat213 (x : ℝ) (hx : 0 ≤ x) : node213 (x+7) = render x row_213 := by
  exact flat195 x hx

private theorem weights214 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,0,2] 2 z vs = value x (⟨[1],[45,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1,0,2] + ∑ j : Fin 4, factor (x+7) [1,1,1,0,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat214 (x : ℝ) (hx : 0 ≤ x) : node214 (x+7) = render x row_214 := by
  unfold node214
  rw [flat212 x hx, flat44 x hx, flat213 x hx, flat172 x hx, flat180 x hx, flat176 x hx, flat188 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights214 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_212.unit)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_213.unit)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_180.unit)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_188.unit))))) (target := row_214.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights214 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_212.three)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_213.three)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_180.three)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.three)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_188.three))))) (target := row_214.three) (by decide +kernel) hx))
  · simp only [rowRule,weights214 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_212.five)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_213.five)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_180.five)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.five)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_188.five))))) (target := row_214.five) (by decide +kernel) hx))

private theorem weights215 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,1,1] 2 z vs = value x (⟨[1],[45,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,1,1,1,1] + ∑ j : Fin 4, factor (x+7) [1,1,1,1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat215 (x : ℝ) (hx : 0 ≤ x) : node215 (x+7) = render x row_215 := by
  unfold node215
  rw [flat207 x hx, flat44 x hx, flat206 x hx, flat172 x hx, flat181 x hx, flat176 x hx, flat174 x hx, flat189 x hx]
  apply rowEq
  · simp only [rowRule,weights215 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_207.unit)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.unit)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.unit))))) (target := row_215.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights215 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_207.three)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.three)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.three)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.three)))) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.three))))) (target := row_215.three) (by decide +kernel) hx))
  · simp only [rowRule,weights215 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_207.five)) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_206.five)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_181.five)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_174.unit) (.lit row_176.five)))) (.mul (.lit ⟨[-9,-1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.five))))) (target := row_215.five) (by decide +kernel) hx))

private theorem weights216 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,1,1] 1 z vs = value x (⟨[-1],[42,5]⟩ : Fraction) * z + value x (⟨[8,1],[42,5]⟩ : Fraction) * vs 0 + value x (⟨[26,3],[42,5]⟩ : Fraction) * vs 1 + value x (⟨[-18,-2],[42,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[42,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,0,1,1] + ∑ j : Fin 4, factor (x+7) [0,0,0,1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat216 (x : ℝ) (hx : 0 ≤ x) : node216 (x+7) = render x row_216 := by
  unfold node216
  rw [flat199 x hx, flat32 x hx, flat201 x hx, flat35 x hx, flat175 x hx, flat40 x hx, flat174 x hx, flat202 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights216 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[42,5]⟩) (.lit row_199.unit)) (.mul (.lit ⟨[8,1],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_201.unit)))) (.mul (.lit ⟨[26,3],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[-18,-2],[42,5]⟩) (.mul (.lit row_174.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[9,1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_202.unit))))) (target := row_216.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights216 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[42,5]⟩) (.lit row_199.three)) (.mul (.lit ⟨[8,1],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_201.three)))) (.mul (.lit ⟨[26,3],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_175.three)))) (.mul (.lit ⟨[-18,-2],[42,5]⟩) (.mul (.lit row_174.unit) (.lit row_40.three)))) (.mul (.lit ⟨[9,1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_202.three))))) (target := row_216.three) (by decide +kernel) hx))
  · simp only [rowRule,weights216 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[42,5]⟩) (.lit row_199.five)) (.mul (.lit ⟨[8,1],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_201.five)))) (.mul (.lit ⟨[26,3],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_175.five)))) (.mul (.lit ⟨[-18,-2],[42,5]⟩) (.mul (.lit row_174.unit) (.lit row_40.five)))) (.mul (.lit ⟨[9,1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_202.five))))) (target := row_216.five) (by decide +kernel) hx))

theorem flat217 (x : ℝ) (hx : 0 ≤ x) : node217 (x+7) = render x row_217 := by
  exact flat187 x hx

private theorem weights218 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,1,0,1] 3 z vs = value x (⟨[-1],[34,4]⟩ : Fraction) * z + value x (⟨[8,1],[34,4]⟩ : Fraction) * vs 0 + value x (⟨[-17,-2],[34,4]⟩ : Fraction) * vs 1 + value x (⟨[25,3],[34,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,1,0,1] + ∑ j : Fin 3, factor (x+7) [0,1,0,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat218 (x : ℝ) (hx : 0 ≤ x) : node218 (x+7) = render x row_218 := by
  unfold node218
  rw [flat32 x hx, flat186 x hx, flat153 x hx, flat123 x hx, flat173 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights218 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_186.unit)))) (.mul (.lit ⟨[-17,-2],[34,4]⟩) (.mul (.lit row_153.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[25,3],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_173.unit))))) (target := row_218.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights218 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_186.three)))) (.mul (.lit ⟨[-17,-2],[34,4]⟩) (.lit qZero))) (.mul (.lit ⟨[25,3],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_173.three))))) (target := row_218.three) (by decide +kernel) hx))
  · simp only [rowRule,weights218 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[34,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[34,4]⟩) (.mul (.lit row_32.unit) (.lit row_186.five)))) (.mul (.lit ⟨[-17,-2],[34,4]⟩) (.lit qZero))) (.mul (.lit ⟨[25,3],[34,4]⟩) (.mul (.lit row_44.unit) (.lit row_173.five))))) (target := row_218.five) (by decide +kernel) hx))

private theorem weights219 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,1,0,1,1] 0 z vs = value x (⟨[1],[43,5]⟩ : Fraction) * z + value x (⟨[35,4],[43,5]⟩ : Fraction) * vs 0 + value x (⟨[-26,-3],[43,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[43,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[43,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,1,0,1,1] + ∑ j : Fin 4, factor (x+7) [0,1,0,1,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat219 (x : ℝ) (hx : 0 ≤ x) : node219 (x+7) = render x row_219 := by
  unfold node219
  rw [flat216 x hx, flat32 x hx, flat217 x hx, flat153 x hx, flat175 x hx, flat173 x hx, flat174 x hx, flat218 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights219 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_216.unit)) (.mul (.lit ⟨[35,4],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_217.unit)))) (.mul (.lit ⟨[-26,-3],[43,5]⟩) (.mul (.lit row_153.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[18,2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_173.unit)))) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_218.unit))))) (target := row_219.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights219 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_216.three)) (.mul (.lit ⟨[35,4],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_217.three)))) (.mul (.lit ⟨[-26,-3],[43,5]⟩) (.mul (.lit row_153.unit) (.lit row_175.three)))) (.mul (.lit ⟨[18,2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_173.three)))) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_218.three))))) (target := row_219.three) (by decide +kernel) hx))
  · simp only [rowRule,weights219 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_216.five)) (.mul (.lit ⟨[35,4],[43,5]⟩) (.mul (.lit row_32.unit) (.lit row_217.five)))) (.mul (.lit ⟨[-26,-3],[43,5]⟩) (.mul (.lit row_153.unit) (.lit row_175.five)))) (.mul (.lit ⟨[18,2],[43,5]⟩) (.mul (.lit row_174.unit) (.lit row_173.five)))) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_218.five))))) (target := row_219.five) (by decide +kernel) hx))

private theorem weights220 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,0,1,1] 4 z vs = value x (⟨[1],[44,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[44,5]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[44,5]⟩ : Fraction) * vs 1 + value x (⟨[-26,-3],[44,5]⟩ : Fraction) * vs 2 + value x (⟨[35,4],[44,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [1,1,0,1,1] + ∑ j : Fin 4, factor (x+7) [1,1,0,1,1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat220 (x : ℝ) (hx : 0 ≤ x) : node220 (x+7) = render x row_220 := by
  unfold node220
  rw [flat219 x hx, flat44 x hx, flat217 x hx, flat172 x hx, flat175 x hx, flat174 x hx, flat187 x hx]
  apply rowEq
  · simp only [rowRule,weights220 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_219.unit)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_217.unit)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[-26,-3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.unit))))) (target := row_220.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights220 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_219.three)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_217.three)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_175.three)))) (.mul (.lit ⟨[-26,-3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_175.three)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.three))))) (target := row_220.three) (by decide +kernel) hx))
  · simp only [rowRule,weights220 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_219.five)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_217.five)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_175.five)))) (.mul (.lit ⟨[-26,-3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_175.five)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.five))))) (target := row_220.five) (by decide +kernel) hx))

private theorem weights221 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,0,1,2] 1 z vs = value x (⟨[-1],[45,5]⟩ : Fraction) * z + value x (⟨[9,1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[27,3],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[-19,-2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,0,1,2] + ∑ j : Fin 4, factor (x+7) [1,1,0,1,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat221 (x : ℝ) (hx : 0 ≤ x) : node221 (x+7) = render x row_221 := by
  unfold node221
  rw [flat220 x hx, flat44 x hx, flat195 x hx, flat172 x hx, flat176 x hx, flat175 x hx, flat194 x hx, flat187 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights221 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_220.unit)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_195.unit)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[-19,-2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[10,1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_187.unit))))) (target := row_221.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights221 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_220.three)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_195.three)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.three)))) (.mul (.lit ⟨[-19,-2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_175.three)))) (.mul (.lit ⟨[10,1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_187.three))))) (target := row_221.three) (by decide +kernel) hx))
  · simp only [rowRule,weights221 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_220.five)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_195.five)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.five)))) (.mul (.lit ⟨[-19,-2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_175.five)))) (.mul (.lit ⟨[10,1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_187.five))))) (target := row_221.five) (by decide +kernel) hx))

private theorem weights222 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,0,1,1] 3 z vs = value x (⟨[-1],[44,5]⟩ : Fraction) * z + value x (⟨[9,1],[44,5]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[44,5]⟩ : Fraction) * vs 1 + value x (⟨[26,3],[44,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[44,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,0,1,1] + ∑ j : Fin 4, factor (x+7) [1,1,0,1,1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat222 (x : ℝ) (hx : 0 ≤ x) : node222 (x+7) = render x row_222 := by
  unfold node222
  rw [flat219 x hx, flat44 x hx, flat217 x hx, flat172 x hx, flat175 x hx, flat174 x hx, flat187 x hx]
  apply rowEq
  · simp only [rowRule,weights222 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[44,5]⟩) (.lit row_219.unit)) (.mul (.lit ⟨[9,1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_217.unit)))) (.mul (.lit ⟨[-18,-2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[26,3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[9,1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.unit))))) (target := row_222.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights222 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[44,5]⟩) (.lit row_219.three)) (.mul (.lit ⟨[9,1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_217.three)))) (.mul (.lit ⟨[-18,-2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_175.three)))) (.mul (.lit ⟨[26,3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_175.three)))) (.mul (.lit ⟨[9,1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.three))))) (target := row_222.three) (by decide +kernel) hx))
  · simp only [rowRule,weights222 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[44,5]⟩) (.lit row_219.five)) (.mul (.lit ⟨[9,1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_217.five)))) (.mul (.lit ⟨[-18,-2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_175.five)))) (.mul (.lit ⟨[26,3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_175.five)))) (.mul (.lit ⟨[9,1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.five))))) (target := row_222.five) (by decide +kernel) hx))

theorem flat223 (x : ℝ) (hx : 0 ≤ x) : node223 (x+7) = render x row_223 := by
  exact flat193 x hx

private theorem weights224 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [1,2] 1 z vs = value x (⟨[-1],[19,2]⟩ : Fraction) * z + value x (⟨[9,1],[19,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,2] + ∑ j : Fin 1, factor (x+7) [1,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat224 (x : ℝ) (hx : 0 ≤ x) : node224 (x+7) = value x row_224.unit := by
  unfold node224
  rw [flat44 x hx, flat179 x hx]
  simp only [rowRule,weights224 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[19,2]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[19,2]⟩) (.mul (.lit row_44.unit) (.lit row_179.unit))))) (target := row_224.unit) (by decide +kernel) hx))

theorem flat225 (x : ℝ) (hx : 0 ≤ x) : node225 (x+7) = value x row_225.unit := by
  exact flat224 x hx

private theorem weights226 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,1,0,2] 3 z vs = value x (⟨[-1],[36,4]⟩ : Fraction) * z + value x (⟨[9,1],[36,4]⟩ : Fraction) * vs 0 + value x (⟨[-18,-2],[36,4]⟩ : Fraction) * vs 1 + value x (⟨[26,3],[36,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,1,0,2] + ∑ j : Fin 3, factor (x+7) [1,1,0,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat226 (x : ℝ) (hx : 0 ≤ x) : node226 (x+7) = render x row_226 := by
  unfold node226
  rw [flat44 x hx, flat180 x hx, flat172 x hx, flat175 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights226 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_180.unit)))) (.mul (.lit ⟨[-18,-2],[36,4]⟩) (.mul (.lit row_172.unit) (.lit row_172.unit)))) (.mul (.lit ⟨[26,3],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_175.unit))))) (target := row_226.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights226 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_180.three)))) (.mul (.lit ⟨[-18,-2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_175.three))))) (target := row_226.three) (by decide +kernel) hx))
  · simp only [rowRule,weights226 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[36,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[36,4]⟩) (.mul (.lit row_44.unit) (.lit row_180.five)))) (.mul (.lit ⟨[-18,-2],[36,4]⟩) (.lit qZero))) (.mul (.lit ⟨[26,3],[36,4]⟩) (.mul (.lit row_179.unit) (.lit row_175.five))))) (target := row_226.five) (by decide +kernel) hx))

private theorem weights227 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,0,2,1] 1 z vs = value x (⟨[-1],[45,5]⟩ : Fraction) * z + value x (⟨[9,1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[27,3],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[-19,-2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[9,1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,0,2,1] + ∑ j : Fin 4, factor (x+7) [1,1,0,2,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat227 (x : ℝ) (hx : 0 ≤ x) : node227 (x+7) = render x row_227 := by
  unfold node227
  rw [flat222 x hx, flat44 x hx, flat223 x hx, flat172 x hx, flat177 x hx, flat175 x hx, flat225 x hx, flat226 x hx]
  apply rowEq
  · simp only [rowRule,weights227 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_222.unit)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_223.unit)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_177.unit)))) (.mul (.lit ⟨[-19,-2],[45,5]⟩) (.mul (.lit row_225.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_226.unit))))) (target := row_227.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights227 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_222.three)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_223.three)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_177.three)))) (.mul (.lit ⟨[-19,-2],[45,5]⟩) (.mul (.lit row_225.unit) (.lit row_175.three)))) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_226.three))))) (target := row_227.three) (by decide +kernel) hx))
  · simp only [rowRule,weights227 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_222.five)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_223.five)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_177.five)))) (.mul (.lit ⟨[-19,-2],[45,5]⟩) (.mul (.lit row_225.unit) (.lit row_175.five)))) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_226.five))))) (target := row_227.five) (by decide +kernel) hx))

private theorem weights228 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,1,0,2] 1 z vs = value x (⟨[-1],[45,5]⟩ : Fraction) * z + value x (⟨[9,1],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[27,3],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[-18,-2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[10,1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,1,0,2] + ∑ j : Fin 4, factor (x+7) [1,1,1,0,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat228 (x : ℝ) (hx : 0 ≤ x) : node228 (x+7) = render x row_228 := by
  unfold node228
  rw [flat212 x hx, flat44 x hx, flat213 x hx, flat172 x hx, flat180 x hx, flat176 x hx, flat188 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights228 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_212.unit)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_213.unit)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_180.unit)))) (.mul (.lit ⟨[-18,-2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[10,1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_188.unit))))) (target := row_228.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights228 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_212.three)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_213.three)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_180.three)))) (.mul (.lit ⟨[-18,-2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.three)))) (.mul (.lit ⟨[10,1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_188.three))))) (target := row_228.three) (by decide +kernel) hx))
  · simp only [rowRule,weights228 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[45,5]⟩) (.lit row_212.five)) (.mul (.lit ⟨[9,1],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_213.five)))) (.mul (.lit ⟨[27,3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_180.five)))) (.mul (.lit ⟨[-18,-2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.five)))) (.mul (.lit ⟨[10,1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_188.five))))) (target := row_228.five) (by decide +kernel) hx))

private theorem weights229 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,0,1,1,1] 4 z vs = value x (⟨[1],[44,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[44,5]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[44,5]⟩ : Fraction) * vs 1 + value x (⟨[-26,-3],[44,5]⟩ : Fraction) * vs 2 + value x (⟨[35,4],[44,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [1,0,1,1,1] + ∑ j : Fin 4, factor (x+7) [1,0,1,1,1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat229 (x : ℝ) (hx : 0 ≤ x) : node229 (x+7) = render x row_229 := by
  unfold node229
  rw [flat210 x hx, flat44 x hx, flat188 x hx, flat123 x hx, flat181 x hx, flat178 x hx, flat174 x hx, flat196 x hx]
  apply rowEq
  · simp only [rowRule,weights229 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_210.unit)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_188.unit)))) (.mul (.lit ⟨[17,2],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_181.unit)))) (.mul (.lit ⟨[-26,-3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_178.unit)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_196.unit))))) (target := row_229.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights229 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_210.three)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_188.three)))) (.mul (.lit ⟨[17,2],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_181.three)))) (.mul (.lit ⟨[-26,-3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_178.three)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_196.three))))) (target := row_229.three) (by decide +kernel) hx))
  · simp only [rowRule,weights229 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_210.five)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_188.five)))) (.mul (.lit ⟨[17,2],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_181.five)))) (.mul (.lit ⟨[-26,-3],[44,5]⟩) (.mul (.lit row_174.unit) (.lit row_178.five)))) (.mul (.lit ⟨[35,4],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_196.five))))) (target := row_229.five) (by decide +kernel) hx))

private theorem weights230 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,1,2] 0 z vs = value x (⟨[1],[28,3]⟩ : Fraction) * z + value x (⟨[19,2],[28,3]⟩ : Fraction) * vs 0 + value x (⟨[-10,-1],[28,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,1,2] + ∑ j : Fin 2, factor (x+7) [1,1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat230 (x : ℝ) (hx : 0 ≤ x) : node230 (x+7) = render x row_230 := by
  unfold node230
  rw [flat176 x hx, flat44 x hx, flat194 x hx, flat172 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights230 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_176.unit)) (.mul (.lit ⟨[19,2],[28,3]⟩) (.mul (.lit row_44.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[-10,-1],[28,3]⟩) (.mul (.lit row_172.unit) (.lit row_179.unit))))) (target := row_230.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights230 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_176.three)) (.mul (.lit ⟨[19,2],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[28,3]⟩) (.lit qZero)))) (target := row_230.three) (by decide +kernel) hx))
  · simp only [rowRule,weights230 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_176.five)) (.mul (.lit ⟨[19,2],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[28,3]⟩) (.lit qZero)))) (target := row_230.five) (by decide +kernel) hx))

private theorem weights231 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,0,1,1,2] 0 z vs = value x (⟨[1],[45,5]⟩ : Fraction) * z + value x (⟨[36,4],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[-28,-3],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[19,2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,0,1,1,2] + ∑ j : Fin 4, factor (x+7) [1,0,1,1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat231 (x : ℝ) (hx : 0 ≤ x) : node231 (x+7) = render x row_231 := by
  unfold node231
  rw [flat229 x hx, flat44 x hx, flat189 x hx, flat123 x hx, flat230 x hx, flat178 x hx, flat194 x hx, flat196 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights231 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_229.unit)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.unit)))) (.mul (.lit ⟨[-28,-3],[45,5]⟩) (.mul (.lit row_123.unit) (.lit row_230.unit)))) (.mul (.lit ⟨[19,2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_178.unit)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_196.unit))))) (target := row_231.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights231 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_229.three)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.three)))) (.mul (.lit ⟨[-28,-3],[45,5]⟩) (.mul (.lit row_123.unit) (.lit row_230.three)))) (.mul (.lit ⟨[19,2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_178.three)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_196.three))))) (target := row_231.three) (by decide +kernel) hx))
  · simp only [rowRule,weights231 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_229.five)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_189.five)))) (.mul (.lit ⟨[-28,-3],[45,5]⟩) (.mul (.lit row_123.unit) (.lit row_230.five)))) (.mul (.lit ⟨[19,2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_178.five)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_196.five))))) (target := row_231.five) (by decide +kernel) hx))

private theorem weights232 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,0,1] 2 z vs = value x (⟨[1],[41,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[41,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[41,5]⟩ : Fraction) * vs 1 + value x (⟨[17,2],[41,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[41,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0,0,1] + ∑ j : Fin 4, factor (x+7) [0,0,0,0,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat232 (x : ℝ) (hx : 0 ≤ x) : node232 (x+7) = render x row_232 := by
  unfold node232
  rw [flat137 x hx, flat32 x hx, flat198 x hx, flat35 x hx, flat159 x hx, flat40 x hx, flat123 x hx, flat118 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights232 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[41,5]⟩) (.lit row_137.unit)) (.mul (.lit ⟨[-8,-1],[41,5]⟩) (.mul (.lit row_32.unit) (.lit row_198.unit)))) (.mul (.lit ⟨[16,2],[41,5]⟩) (.mul (.lit row_35.unit) (.lit row_159.unit)))) (.mul (.lit ⟨[17,2],[41,5]⟩) (.mul (.lit row_123.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[-9,-1],[41,5]⟩) (.mul (.lit row_44.unit) (.lit row_118.unit))))) (target := row_232.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights232 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[41,5]⟩) (.lit row_137.three)) (.mul (.lit ⟨[-8,-1],[41,5]⟩) (.mul (.lit row_32.unit) (.lit row_198.three)))) (.mul (.lit ⟨[16,2],[41,5]⟩) (.mul (.lit row_35.unit) (.lit row_159.three)))) (.mul (.lit ⟨[17,2],[41,5]⟩) (.mul (.lit row_123.unit) (.lit row_40.three)))) (.mul (.lit ⟨[-9,-1],[41,5]⟩) (.mul (.lit row_44.unit) (.lit row_118.three))))) (target := row_232.three) (by decide +kernel) hx))
  · simp only [rowRule,weights232 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[41,5]⟩) (.lit row_137.five)) (.mul (.lit ⟨[-8,-1],[41,5]⟩) (.mul (.lit row_32.unit) (.lit row_198.five)))) (.mul (.lit ⟨[16,2],[41,5]⟩) (.mul (.lit row_35.unit) (.lit row_159.five)))) (.mul (.lit ⟨[17,2],[41,5]⟩) (.mul (.lit row_123.unit) (.lit row_40.five)))) (.mul (.lit ⟨[-9,-1],[41,5]⟩) (.mul (.lit row_44.unit) (.lit row_118.five))))) (target := row_232.five) (by decide +kernel) hx))

theorem flat233 (x : ℝ) (hx : 0 ≤ x) : node233 (x+7) = render x row_233 := by
  exact flat201 x hx

private theorem weights234 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,0,1] 2 z vs = value x (⟨[1],[33,4]⟩ : Fraction) * z + value x (⟨[-8,-1],[33,4]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[33,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[33,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0,1] + ∑ j : Fin 3, factor (x+7) [0,0,0,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat234 (x : ℝ) (hx : 0 ≤ x) : node234 (x+7) = render x row_234 := by
  unfold node234
  rw [flat32 x hx, flat159 x hx, flat35 x hx, flat123 x hx, flat40 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights234 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.unit)))) (.mul (.lit ⟨[16,2],[33,4]⟩) (.mul (.lit row_35.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[9,1],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.unit))))) (target := row_234.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights234 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.three)))) (.mul (.lit ⟨[16,2],[33,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.three))))) (target := row_234.three) (by decide +kernel) hx))
  · simp only [rowRule,weights234 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[33,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[33,4]⟩) (.mul (.lit row_32.unit) (.lit row_159.five)))) (.mul (.lit ⟨[16,2],[33,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[33,4]⟩) (.mul (.lit row_44.unit) (.lit row_40.five))))) (target := row_234.five) (by decide +kernel) hx))

private theorem weights235 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,1,0,1] 0 z vs = value x (⟨[1],[42,5]⟩ : Fraction) * z + value x (⟨[34,4],[42,5]⟩ : Fraction) * vs 0 + value x (⟨[-26,-3],[42,5]⟩ : Fraction) * vs 1 + value x (⟨[17,2],[42,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[42,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,0,1,0,1] + ∑ j : Fin 4, factor (x+7) [0,0,1,0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat235 (x : ℝ) (hx : 0 ≤ x) : node235 (x+7) = render x row_235 := by
  unfold node235
  rw [flat232 x hx, flat32 x hx, flat233 x hx, flat35 x hx, flat186 x hx, flat200 x hx, flat123 x hx, flat234 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights235 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[42,5]⟩) (.lit row_232.unit)) (.mul (.lit ⟨[34,4],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_233.unit)))) (.mul (.lit ⟨[-26,-3],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_186.unit)))) (.mul (.lit ⟨[17,2],[42,5]⟩) (.mul (.lit row_123.unit) (.lit row_200.unit)))) (.mul (.lit ⟨[-9,-1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_234.unit))))) (target := row_235.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights235 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[42,5]⟩) (.lit row_232.three)) (.mul (.lit ⟨[34,4],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_233.three)))) (.mul (.lit ⟨[-26,-3],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_186.three)))) (.mul (.lit ⟨[17,2],[42,5]⟩) (.mul (.lit row_123.unit) (.lit row_200.three)))) (.mul (.lit ⟨[-9,-1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_234.three))))) (target := row_235.three) (by decide +kernel) hx))
  · simp only [rowRule,weights235 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[42,5]⟩) (.lit row_232.five)) (.mul (.lit ⟨[34,4],[42,5]⟩) (.mul (.lit row_32.unit) (.lit row_233.five)))) (.mul (.lit ⟨[-26,-3],[42,5]⟩) (.mul (.lit row_35.unit) (.lit row_186.five)))) (.mul (.lit ⟨[17,2],[42,5]⟩) (.mul (.lit row_123.unit) (.lit row_200.five)))) (.mul (.lit ⟨[-9,-1],[42,5]⟩) (.mul (.lit row_44.unit) (.lit row_234.five))))) (target := row_235.five) (by decide +kernel) hx))

private theorem weights236 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,0,1,0,1] 4 z vs = value x (⟨[1],[43,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[43,5]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[43,5]⟩ : Fraction) * vs 1 + value x (⟨[-26,-3],[43,5]⟩ : Fraction) * vs 2 + value x (⟨[34,4],[43,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [1,0,1,0,1] + ∑ j : Fin 4, factor (x+7) [1,0,1,0,1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat236 (x : ℝ) (hx : 0 ≤ x) : node236 (x+7) = render x row_236 := by
  unfold node236
  rw [flat235 x hx, flat44 x hx, flat233 x hx, flat123 x hx, flat186 x hx, flat178 x hx, flat201 x hx]
  apply rowEq
  · simp only [rowRule,weights236 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_235.unit)) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_233.unit)))) (.mul (.lit ⟨[17,2],[43,5]⟩) (.mul (.lit row_123.unit) (.lit row_186.unit)))) (.mul (.lit ⟨[-26,-3],[43,5]⟩) (.mul (.lit row_123.unit) (.lit row_178.unit)))) (.mul (.lit ⟨[34,4],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_201.unit))))) (target := row_236.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights236 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_235.three)) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_233.three)))) (.mul (.lit ⟨[17,2],[43,5]⟩) (.mul (.lit row_123.unit) (.lit row_186.three)))) (.mul (.lit ⟨[-26,-3],[43,5]⟩) (.mul (.lit row_123.unit) (.lit row_178.three)))) (.mul (.lit ⟨[34,4],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_201.three))))) (target := row_236.three) (by decide +kernel) hx))
  · simp only [rowRule,weights236 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[43,5]⟩) (.lit row_235.five)) (.mul (.lit ⟨[-9,-1],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_233.five)))) (.mul (.lit ⟨[17,2],[43,5]⟩) (.mul (.lit row_123.unit) (.lit row_186.five)))) (.mul (.lit ⟨[-26,-3],[43,5]⟩) (.mul (.lit row_123.unit) (.lit row_178.five)))) (.mul (.lit ⟨[34,4],[43,5]⟩) (.mul (.lit row_44.unit) (.lit row_201.five))))) (target := row_236.five) (by decide +kernel) hx))

private theorem weights237 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,0,1,0,2] 2 z vs = value x (⟨[1],[44,5]⟩ : Fraction) * z + value x (⟨[-9,-1],[44,5]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[44,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[44,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[44,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,0,1,0,2] + ∑ j : Fin 4, factor (x+7) [1,0,1,0,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat237 (x : ℝ) (hx : 0 ≤ x) : node237 (x+7) = render x row_237 := by
  unfold node237
  rw [flat236 x hx, flat44 x hx, flat187 x hx, flat123 x hx, flat180 x hx, flat178 x hx, flat172 x hx, flat201 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights237 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_236.unit)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.unit)))) (.mul (.lit ⟨[17,2],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_180.unit)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_178.unit)))) (.mul (.lit ⟨[-10,-1],[44,5]⟩) (.mul (.lit row_179.unit) (.lit row_201.unit))))) (target := row_237.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights237 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_236.three)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.three)))) (.mul (.lit ⟨[17,2],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_180.three)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_178.three)))) (.mul (.lit ⟨[-10,-1],[44,5]⟩) (.mul (.lit row_179.unit) (.lit row_201.three))))) (target := row_237.three) (by decide +kernel) hx))
  · simp only [rowRule,weights237 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[44,5]⟩) (.lit row_236.five)) (.mul (.lit ⟨[-9,-1],[44,5]⟩) (.mul (.lit row_44.unit) (.lit row_187.five)))) (.mul (.lit ⟨[17,2],[44,5]⟩) (.mul (.lit row_123.unit) (.lit row_180.five)))) (.mul (.lit ⟨[18,2],[44,5]⟩) (.mul (.lit row_172.unit) (.lit row_178.five)))) (.mul (.lit ⟨[-10,-1],[44,5]⟩) (.mul (.lit row_179.unit) (.lit row_201.five))))) (target := row_237.five) (by decide +kernel) hx))

private theorem weights238 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,0,2] 2 z vs = value x (⟨[1],[28,3]⟩ : Fraction) * z + value x (⟨[-10,-1],[28,3]⟩ : Fraction) * vs 0 + value x (⟨[18,2],[28,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,0,2] + ∑ j : Fin 2, factor (x+7) [2,0,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat238 (x : ℝ) (hx : 0 ≤ x) : node238 (x+7) = render x row_238 := by
  unfold node238
  rw [flat180 x hx, flat179 x hx, flat172 x hx, flat174 x hx]
  apply rowEq
  · simp only [rowRule,weights238 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_180.unit)) (.mul (.lit ⟨[-10,-1],[28,3]⟩) (.mul (.lit row_179.unit) (.lit row_172.unit)))) (.mul (.lit ⟨[18,2],[28,3]⟩) (.mul (.lit row_174.unit) (.lit row_179.unit))))) (target := row_238.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights238 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_180.three)) (.mul (.lit ⟨[-10,-1],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[18,2],[28,3]⟩) (.lit qZero)))) (target := row_238.three) (by decide +kernel) hx))
  · simp only [rowRule,weights238 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[28,3]⟩) (.lit row_180.five)) (.mul (.lit ⟨[-10,-1],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[18,2],[28,3]⟩) (.lit qZero)))) (target := row_238.five) (by decide +kernel) hx))

theorem flat239 (x : ℝ) (hx : 0 ≤ x) : node239 (x+7) = render x row_239 := by
  exact flat238 x hx

private theorem weights240 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,0,2] 2 z vs = value x (⟨[1],[27,3]⟩ : Fraction) * z + value x (⟨[-9,-1],[27,3]⟩ : Fraction) * vs 0 + value x (⟨[17,2],[27,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,0,2] + ∑ j : Fin 2, factor (x+7) [1,0,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat240 (x : ℝ) (hx : 0 ≤ x) : node240 (x+7) = render x row_240 := by
  unfold node240
  rw [flat178 x hx, flat44 x hx, flat172 x hx, flat123 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights240 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_178.unit)) (.mul (.lit ⟨[-9,-1],[27,3]⟩) (.mul (.lit row_44.unit) (.lit row_172.unit)))) (.mul (.lit ⟨[17,2],[27,3]⟩) (.mul (.lit row_123.unit) (.lit row_179.unit))))) (target := row_240.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights240 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_178.three)) (.mul (.lit ⟨[-9,-1],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[17,2],[27,3]⟩) (.lit qZero)))) (target := row_240.three) (by decide +kernel) hx))
  · simp only [rowRule,weights240 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[27,3]⟩) (.lit row_178.five)) (.mul (.lit ⟨[-9,-1],[27,3]⟩) (.lit qZero))) (.mul (.lit ⟨[17,2],[27,3]⟩) (.lit qZero)))) (target := row_240.five) (by decide +kernel) hx))

private theorem weights241 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,0,2,0,2] 0 z vs = value x (⟨[1],[45,5]⟩ : Fraction) * z + value x (⟨[36,4],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[-28,-3],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[18,2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,0,2,0,2] + ∑ j : Fin 4, factor (x+7) [1,0,2,0,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat241 (x : ℝ) (hx : 0 ≤ x) : node241 (x+7) = render x row_241 := by
  unfold node241
  rw [flat237 x hx, flat44 x hx, flat193 x hx, flat123 x hx, flat239 x hx, flat240 x hx, flat172 x hx, flat191 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights241 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_237.unit)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_193.unit)))) (.mul (.lit ⟨[-28,-3],[45,5]⟩) (.mul (.lit row_123.unit) (.lit row_239.unit)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_240.unit)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_191.unit))))) (target := row_241.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights241 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_237.three)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_193.three)))) (.mul (.lit ⟨[-28,-3],[45,5]⟩) (.mul (.lit row_123.unit) (.lit row_239.three)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_240.three)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_191.three))))) (target := row_241.three) (by decide +kernel) hx))
  · simp only [rowRule,weights241 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_237.five)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_193.five)))) (.mul (.lit ⟨[-28,-3],[45,5]⟩) (.mul (.lit row_123.unit) (.lit row_239.five)))) (.mul (.lit ⟨[18,2],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_240.five)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_191.five))))) (target := row_241.five) (by decide +kernel) hx))

private theorem weights242 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [1,1,0,1,2] 0 z vs = value x (⟨[1],[45,5]⟩ : Fraction) * z + value x (⟨[36,4],[45,5]⟩ : Fraction) * vs 0 + value x (⟨[-27,-3],[45,5]⟩ : Fraction) * vs 1 + value x (⟨[19,2],[45,5]⟩ : Fraction) * vs 2 + value x (⟨[-10,-1],[45,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,1,0,1,2] + ∑ j : Fin 4, factor (x+7) [1,1,0,1,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat242 (x : ℝ) (hx : 0 ≤ x) : node242 (x+7) = render x row_242 := by
  unfold node242
  rw [flat220 x hx, flat44 x hx, flat195 x hx, flat172 x hx, flat176 x hx, flat175 x hx, flat194 x hx, flat187 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights242 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_220.unit)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_195.unit)))) (.mul (.lit ⟨[-27,-3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.unit)))) (.mul (.lit ⟨[19,2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_175.unit)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_187.unit))))) (target := row_242.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights242 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_220.three)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_195.three)))) (.mul (.lit ⟨[-27,-3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.three)))) (.mul (.lit ⟨[19,2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_175.three)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_187.three))))) (target := row_242.three) (by decide +kernel) hx))
  · simp only [rowRule,weights242 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[45,5]⟩) (.lit row_220.five)) (.mul (.lit ⟨[36,4],[45,5]⟩) (.mul (.lit row_44.unit) (.lit row_195.five)))) (.mul (.lit ⟨[-27,-3],[45,5]⟩) (.mul (.lit row_172.unit) (.lit row_176.five)))) (.mul (.lit ⟨[19,2],[45,5]⟩) (.mul (.lit row_194.unit) (.lit row_175.five)))) (.mul (.lit ⟨[-10,-1],[45,5]⟩) (.mul (.lit row_179.unit) (.lit row_187.five))))) (target := row_242.five) (by decide +kernel) hx))

private theorem weights243 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [2,2] 1 z vs = value x (⟨[-1],[20,2]⟩ : Fraction) * z + value x (⟨[10,1],[20,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,2] + ∑ j : Fin 1, factor (x+7) [2,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat243 (x : ℝ) (hx : 0 ≤ x) : node243 (x+7) = value x row_243.unit := by
  unfold node243
  rw [flat179 x hx]
  simp only [rowRule,weights243 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[20,2]⟩) (.lit qZero)) (.mul (.lit ⟨[10,1],[20,2]⟩) (.mul (.lit row_179.unit) (.lit row_179.unit))))) (target := row_243.unit) (by decide +kernel) hx))

private theorem weights244 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,1,2] 1 z vs = value x (⟨[-1],[28,3]⟩ : Fraction) * z + value x (⟨[9,1],[28,3]⟩ : Fraction) * vs 0 + value x (⟨[10,1],[28,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [1,1,2] + ∑ j : Fin 2, factor (x+7) [1,1,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat244 (x : ℝ) (hx : 0 ≤ x) : node244 (x+7) = render x row_244 := by
  unfold node244
  rw [flat176 x hx, flat44 x hx, flat194 x hx, flat172 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights244 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[28,3]⟩) (.lit row_176.unit)) (.mul (.lit ⟨[9,1],[28,3]⟩) (.mul (.lit row_44.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[10,1],[28,3]⟩) (.mul (.lit row_172.unit) (.lit row_179.unit))))) (target := row_244.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights244 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[28,3]⟩) (.lit row_176.three)) (.mul (.lit ⟨[9,1],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[28,3]⟩) (.lit qZero)))) (target := row_244.three) (by decide +kernel) hx))
  · simp only [rowRule,weights244 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[28,3]⟩) (.lit row_176.five)) (.mul (.lit ⟨[9,1],[28,3]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[28,3]⟩) (.lit qZero)))) (target := row_244.five) (by decide +kernel) hx))

theorem flat245 (x : ℝ) (hx : 0 ≤ x) : node245 (x+7) = value x row_245.unit := by
  exact flat243 x hx

private theorem weights246 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,2,2] 0 z vs = value x (⟨[1],[29,3]⟩ : Fraction) * z + value x (⟨[20,2],[29,3]⟩ : Fraction) * vs 0 + value x (⟨[-10,-1],[29,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [1,2,2] + ∑ j : Fin 2, factor (x+7) [1,2,2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat246 (x : ℝ) (hx : 0 ≤ x) : node246 (x+7) = render x row_246 := by
  unfold node246
  rw [flat244 x hx, flat44 x hx, flat245 x hx, flat224 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights246 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_244.unit)) (.mul (.lit ⟨[20,2],[29,3]⟩) (.mul (.lit row_44.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[-10,-1],[29,3]⟩) (.mul (.lit row_224.unit) (.lit row_179.unit))))) (target := row_246.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights246 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_244.three)) (.mul (.lit ⟨[20,2],[29,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[29,3]⟩) (.lit qZero)))) (target := row_246.three) (by decide +kernel) hx))
  · simp only [rowRule,weights246 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_244.five)) (.mul (.lit ⟨[20,2],[29,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-10,-1],[29,3]⟩) (.lit qZero)))) (target := row_246.five) (by decide +kernel) hx))

private theorem weights247 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,2,2] 2 z vs = value x (⟨[1],[30,3]⟩ : Fraction) * z + value x (⟨[-10,-1],[30,3]⟩ : Fraction) * vs 0 + value x (⟨[20,2],[30,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,2,2] + ∑ j : Fin 2, factor (x+7) [2,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat247 (x : ℝ) (hx : 0 ≤ x) : node247 (x+7) = render x row_247 := by
  unfold node247
  rw [flat246 x hx, flat179 x hx, flat245 x hx, flat243 x hx]
  apply rowEq
  · simp only [rowRule,weights247 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_246.unit)) (.mul (.lit ⟨[-10,-1],[30,3]⟩) (.mul (.lit row_179.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[20,2],[30,3]⟩) (.mul (.lit row_243.unit) (.lit row_179.unit))))) (target := row_247.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights247 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_246.three)) (.mul (.lit ⟨[-10,-1],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[20,2],[30,3]⟩) (.lit qZero)))) (target := row_247.three) (by decide +kernel) hx))
  · simp only [rowRule,weights247 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_246.five)) (.mul (.lit ⟨[-10,-1],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[20,2],[30,3]⟩) (.lit qZero)))) (target := row_247.five) (by decide +kernel) hx))

private theorem weights248 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,2,2] 1 z vs = value x (⟨[-1],[30,3]⟩ : Fraction) * z + value x (⟨[10,1],[30,3]⟩ : Fraction) * vs 0 + value x (⟨[10,1],[30,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [2,2,2] + ∑ j : Fin 2, factor (x+7) [2,2,2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat248 (x : ℝ) (hx : 0 ≤ x) : node248 (x+7) = render x row_248 := by
  unfold node248
  rw [flat246 x hx, flat179 x hx, flat245 x hx, flat243 x hx]
  apply rowEq
  · simp only [rowRule,weights248 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[30,3]⟩) (.lit row_246.unit)) (.mul (.lit ⟨[10,1],[30,3]⟩) (.mul (.lit row_179.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[10,1],[30,3]⟩) (.mul (.lit row_243.unit) (.lit row_179.unit))))) (target := row_248.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights248 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[30,3]⟩) (.lit row_246.three)) (.mul (.lit ⟨[10,1],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[30,3]⟩) (.lit qZero)))) (target := row_248.three) (by decide +kernel) hx))
  · simp only [rowRule,weights248 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[30,3]⟩) (.lit row_246.five)) (.mul (.lit ⟨[10,1],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[10,1],[30,3]⟩) (.lit qZero)))) (target := row_248.five) (by decide +kernel) hx))

private theorem weights249 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,1,2] 2 z vs = value x (⟨[1],[29,3]⟩ : Fraction) * z + value x (⟨[-10,-1],[29,3]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[29,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [2,1,2] + ∑ j : Fin 2, factor (x+7) [2,1,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat249 (x : ℝ) (hx : 0 ≤ x) : node249 (x+7) = render x row_249 := by
  unfold node249
  rw [flat230 x hx, flat179 x hx, flat194 x hx]
  apply rowEq
  · simp only [rowRule,weights249 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_230.unit)) (.mul (.lit ⟨[-10,-1],[29,3]⟩) (.mul (.lit row_179.unit) (.lit row_194.unit)))) (.mul (.lit ⟨[19,2],[29,3]⟩) (.mul (.lit row_194.unit) (.lit row_179.unit))))) (target := row_249.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights249 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_230.three)) (.mul (.lit ⟨[-10,-1],[29,3]⟩) (.lit qZero))) (.mul (.lit ⟨[19,2],[29,3]⟩) (.lit qZero)))) (target := row_249.three) (by decide +kernel) hx))
  · simp only [rowRule,weights249 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_230.five)) (.mul (.lit ⟨[-10,-1],[29,3]⟩) (.lit qZero))) (.mul (.lit ⟨[19,2],[29,3]⟩) (.lit qZero)))) (target := row_249.five) (by decide +kernel) hx))

theorem flat250 (x : ℝ) (hx : 0 ≤ x) : node250 (x+7) = value x row_250.unit := by
  norm_num [node250,single,baseThree,baseFive,render,row_250,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> field_simp (disch := positivity) <;> ring

private theorem weights251 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [2,1,3] 0 z vs = value x (⟨[1],[30,3]⟩ : Fraction) * z + value x (⟨[20,2],[30,3]⟩ : Fraction) * vs 0 + value x (⟨[-11,-1],[30,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [2,1,3] + ∑ j : Fin 2, factor (x+7) [2,1,3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat251 (x : ℝ) (hx : 0 ≤ x) : node251 (x+7) = render x row_251 := by
  unfold node251
  rw [flat249 x hx, flat179 x hx, flat243 x hx, flat194 x hx, flat250 x hx]
  apply rowEq
  · simp only [rowRule,weights251 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_249.unit)) (.mul (.lit ⟨[20,2],[30,3]⟩) (.mul (.lit row_179.unit) (.lit row_243.unit)))) (.mul (.lit ⟨[-11,-1],[30,3]⟩) (.mul (.lit row_194.unit) (.lit row_250.unit))))) (target := row_251.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights251 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_249.three)) (.mul (.lit ⟨[20,2],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-11,-1],[30,3]⟩) (.lit qZero)))) (target := row_251.three) (by decide +kernel) hx))
  · simp only [rowRule,weights251 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[30,3]⟩) (.lit row_249.five)) (.mul (.lit ⟨[20,2],[30,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-11,-1],[30,3]⟩) (.lit qZero)))) (target := row_251.five) (by decide +kernel) hx))

theorem flat252 (x : ℝ) (hx : 0 ≤ x) : node252 (x+7) = render x row_252 := by
  exact flat247 x hx

private theorem weights253 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [1,2,2] 2 z vs = value x (⟨[1],[29,3]⟩ : Fraction) * z + value x (⟨[-9,-1],[29,3]⟩ : Fraction) * vs 0 + value x (⟨[19,2],[29,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [1,2,2] + ∑ j : Fin 2, factor (x+7) [1,2,2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat253 (x : ℝ) (hx : 0 ≤ x) : node253 (x+7) = render x row_253 := by
  unfold node253
  rw [flat244 x hx, flat44 x hx, flat245 x hx, flat224 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights253 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_244.unit)) (.mul (.lit ⟨[-9,-1],[29,3]⟩) (.mul (.lit row_44.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[19,2],[29,3]⟩) (.mul (.lit row_224.unit) (.lit row_179.unit))))) (target := row_253.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights253 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_244.three)) (.mul (.lit ⟨[-9,-1],[29,3]⟩) (.lit qZero))) (.mul (.lit ⟨[19,2],[29,3]⟩) (.lit qZero)))) (target := row_253.three) (by decide +kernel) hx))
  · simp only [rowRule,weights253 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[29,3]⟩) (.lit row_244.five)) (.mul (.lit ⟨[-9,-1],[29,3]⟩) (.lit qZero))) (.mul (.lit ⟨[19,2],[29,3]⟩) (.lit qZero)))) (target := row_253.five) (by decide +kernel) hx))

private theorem weights254 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [1,2,2,2] 3 z vs = value x (⟨[-1],[39,4]⟩ : Fraction) * z + value x (⟨[9,1],[39,4]⟩ : Fraction) * vs 0 + value x (⟨[-19,-2],[39,4]⟩ : Fraction) * vs 1 + value x (⟨[29,3],[39,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [1,2,2,2] + ∑ j : Fin 3, factor (x+7) [1,2,2,2] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat254 (x : ℝ) (hx : 0 ≤ x) : node254 (x+7) = render x row_254 := by
  unfold node254
  rw [flat44 x hx, flat252 x hx, flat224 x hx, flat245 x hx, flat253 x hx, flat179 x hx]
  apply rowEq
  · simp only [rowRule,weights254 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.unit)))) (.mul (.lit ⟨[-19,-2],[39,4]⟩) (.mul (.lit row_224.unit) (.lit row_245.unit)))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.unit))))) (target := row_254.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights254 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.three)))) (.mul (.lit ⟨[-19,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.three))))) (target := row_254.three) (by decide +kernel) hx))
  · simp only [rowRule,weights254 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[39,4]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[39,4]⟩) (.mul (.lit row_44.unit) (.lit row_252.five)))) (.mul (.lit ⟨[-19,-2],[39,4]⟩) (.lit qZero))) (.mul (.lit ⟨[29,3],[39,4]⟩) (.mul (.lit row_179.unit) (.lit row_253.five))))) (target := row_254.five) (by decide +kernel) hx))

end A181199.CertifiedPathOracle
