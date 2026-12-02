import CheckedNodesB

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

private theorem weights90 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-2,-1,0] 1 z vs = value x (⟨[-1],[35,5]⟩ : Fraction) * z + value x (⟨[7,1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[21,3],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[-15,-2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,-2,-1,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-2,-1,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat90 (x : ℝ) (hx : 0 ≤ x) : node90 (x+7) = render x row_90 := by
  unfold node90
  rw [flat89 x hx, flat0 x hx, flat59 x hx, flat3 x hx, flat28 x hx, flat27 x hx, flat34 x hx, flat52 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights90 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_89.unit)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_59.unit)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[-15,-2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[8,1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_52.unit))))) (target := row_90.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights90 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_89.three)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_59.three)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.three)))) (.mul (.lit ⟨[-15,-2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_27.three)))) (.mul (.lit ⟨[8,1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_52.three))))) (target := row_90.three) (by decide +kernel) hx))
  · simp only [rowRule,weights90 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_89.five)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_59.five)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.five)))) (.mul (.lit ⟨[-15,-2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_27.five)))) (.mul (.lit ⟨[8,1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_52.five))))) (target := row_90.five) (by decide +kernel) hx))

private theorem weights91 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-2,-1,-1] 3 z vs = value x (⟨[-1],[34,5]⟩ : Fraction) * z + value x (⟨[7,1],[34,5]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[34,5]⟩ : Fraction) * vs 1 + value x (⟨[20,3],[34,5]⟩ : Fraction) * vs 2 + value x (⟨[7,1],[34,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-2,-1,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-2,-1,-1] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat91 (x : ℝ) (hx : 0 ≤ x) : node91 (x+7) = render x row_91 := by
  unfold node91
  rw [flat88 x hx, flat0 x hx, flat86 x hx, flat3 x hx, flat27 x hx, flat25 x hx, flat52 x hx]
  apply rowEq
  · simp only [rowRule,weights91 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[34,5]⟩) (.lit row_88.unit)) (.mul (.lit ⟨[7,1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_86.unit)))) (.mul (.lit ⟨[-14,-2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[20,3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[7,1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.unit))))) (target := row_91.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights91 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[34,5]⟩) (.lit row_88.three)) (.mul (.lit ⟨[7,1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_86.three)))) (.mul (.lit ⟨[-14,-2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_27.three)))) (.mul (.lit ⟨[20,3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_27.three)))) (.mul (.lit ⟨[7,1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.three))))) (target := row_91.three) (by decide +kernel) hx))
  · simp only [rowRule,weights91 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[34,5]⟩) (.lit row_88.five)) (.mul (.lit ⟨[7,1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_86.five)))) (.mul (.lit ⟨[-14,-2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_27.five)))) (.mul (.lit ⟨[20,3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_27.five)))) (.mul (.lit ⟨[7,1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.five))))) (target := row_91.five) (by decide +kernel) hx))

theorem flat92 (x : ℝ) (hx : 0 ≤ x) : node92 (x+7) = render x row_92 := by
  exact flat58 x hx

theorem flat93 (x : ℝ) (hx : 0 ≤ x) : node93 (x+7) = value x row_93.unit := by
  exact flat38 x hx

private theorem weights94 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-2,0] 3 z vs = value x (⟨[-1],[28,4]⟩ : Fraction) * z + value x (⟨[7,1],[28,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[28,4]⟩ : Fraction) * vs 1 + value x (⟨[20,3],[28,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-2,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,-2,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat94 (x : ℝ) (hx : 0 ≤ x) : node94 (x+7) = render x row_94 := by
  unfold node94
  rw [flat0 x hx, flat33 x hx, flat3 x hx, flat27 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights94 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_33.unit)))) (.mul (.lit ⟨[-14,-2],[28,4]⟩) (.mul (.lit row_3.unit) (.lit row_3.unit)))) (.mul (.lit ⟨[20,3],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_27.unit))))) (target := row_94.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights94 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_33.three)))) (.mul (.lit ⟨[-14,-2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_27.three))))) (target := row_94.three) (by decide +kernel) hx))
  · simp only [rowRule,weights94 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[28,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[28,4]⟩) (.mul (.lit row_0.unit) (.lit row_33.five)))) (.mul (.lit ⟨[-14,-2],[28,4]⟩) (.lit qZero))) (.mul (.lit ⟨[20,3],[28,4]⟩) (.mul (.lit row_32.unit) (.lit row_27.five))))) (target := row_94.five) (by decide +kernel) hx))

private theorem weights95 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-2,0,-1] 1 z vs = value x (⟨[-1],[35,5]⟩ : Fraction) * z + value x (⟨[7,1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[21,3],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[-15,-2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[7,1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,-2,0,-1] + ∑ j : Fin 4, factor (x+7) [-1,-1,-2,0,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat95 (x : ℝ) (hx : 0 ≤ x) : node95 (x+7) = render x row_95 := by
  unfold node95
  rw [flat91 x hx, flat0 x hx, flat92 x hx, flat3 x hx, flat29 x hx, flat27 x hx, flat93 x hx, flat94 x hx]
  apply rowEq
  · simp only [rowRule,weights95 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_91.unit)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_92.unit)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_29.unit)))) (.mul (.lit ⟨[-15,-2],[35,5]⟩) (.mul (.lit row_93.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_94.unit))))) (target := row_95.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights95 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_91.three)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_92.three)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_29.three)))) (.mul (.lit ⟨[-15,-2],[35,5]⟩) (.mul (.lit row_93.unit) (.lit row_27.three)))) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_94.three))))) (target := row_95.three) (by decide +kernel) hx))
  · simp only [rowRule,weights95 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_91.five)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_92.five)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_29.five)))) (.mul (.lit ⟨[-15,-2],[35,5]⟩) (.mul (.lit row_93.unit) (.lit row_27.five)))) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_94.five))))) (target := row_95.five) (by decide +kernel) hx))

private theorem weights96 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-2,0] 1 z vs = value x (⟨[-1],[35,5]⟩ : Fraction) * z + value x (⟨[7,1],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[21,3],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[-14,-2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,-1,-2,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-2,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat96 (x : ℝ) (hx : 0 ≤ x) : node96 (x+7) = render x row_96 := by
  unfold node96
  rw [flat81 x hx, flat0 x hx, flat82 x hx, flat3 x hx, flat33 x hx, flat28 x hx, flat53 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights96 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_81.unit)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_82.unit)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_33.unit)))) (.mul (.lit ⟨[-14,-2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[8,1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_53.unit))))) (target := row_96.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights96 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_81.three)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_82.three)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_33.three)))) (.mul (.lit ⟨[-14,-2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.three)))) (.mul (.lit ⟨[8,1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_53.three))))) (target := row_96.three) (by decide +kernel) hx))
  · simp only [rowRule,weights96 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[35,5]⟩) (.lit row_81.five)) (.mul (.lit ⟨[7,1],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_82.five)))) (.mul (.lit ⟨[21,3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_33.five)))) (.mul (.lit ⟨[-14,-2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.five)))) (.mul (.lit ⟨[8,1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_53.five))))) (target := row_96.five) (by decide +kernel) hx))

private theorem weights97 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-2,-1,-1,-1] 4 z vs = value x (⟨[1],[34,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[34,5]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[34,5]⟩ : Fraction) * vs 1 + value x (⟨[-20,-3],[34,5]⟩ : Fraction) * vs 2 + value x (⟨[27,4],[34,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [-1,-2,-1,-1,-1] + ∑ j : Fin 4, factor (x+7) [-1,-2,-1,-1,-1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat97 (x : ℝ) (hx : 0 ≤ x) : node97 (x+7) = render x row_97 := by
  unfold node97
  rw [flat79 x hx, flat0 x hx, flat53 x hx, flat2 x hx, flat46 x hx, flat31 x hx, flat25 x hx, flat60 x hx]
  apply rowEq
  · simp only [rowRule,weights97 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_79.unit)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_53.unit)))) (.mul (.lit ⟨[13,2],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_46.unit)))) (.mul (.lit ⟨[-20,-3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_31.unit)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_60.unit))))) (target := row_97.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights97 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_79.three)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_53.three)))) (.mul (.lit ⟨[13,2],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_46.three)))) (.mul (.lit ⟨[-20,-3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_31.three)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_60.three))))) (target := row_97.three) (by decide +kernel) hx))
  · simp only [rowRule,weights97 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_79.five)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_53.five)))) (.mul (.lit ⟨[13,2],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_46.five)))) (.mul (.lit ⟨[-20,-3],[34,5]⟩) (.mul (.lit row_25.unit) (.lit row_31.five)))) (.mul (.lit ⟨[27,4],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_60.five))))) (target := row_97.five) (by decide +kernel) hx))

private theorem weights98 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-2,-1,-1,0] 0 z vs = value x (⟨[1],[35,5]⟩ : Fraction) * z + value x (⟨[28,4],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[-22,-3],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[15,2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-2,-1,-1,0] + ∑ j : Fin 4, factor (x+7) [-1,-2,-1,-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat98 (x : ℝ) (hx : 0 ≤ x) : node98 (x+7) = render x row_98 := by
  unfold node98
  rw [flat97 x hx, flat0 x hx, flat54 x hx, flat2 x hx, flat42 x hx, flat31 x hx, flat34 x hx, flat60 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights98 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_97.unit)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.unit)))) (.mul (.lit ⟨[-22,-3],[35,5]⟩) (.mul (.lit row_2.unit) (.lit row_42.unit)))) (.mul (.lit ⟨[15,2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_31.unit)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_60.unit))))) (target := row_98.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights98 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_97.three)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.three)))) (.mul (.lit ⟨[-22,-3],[35,5]⟩) (.mul (.lit row_2.unit) (.lit row_42.three)))) (.mul (.lit ⟨[15,2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_31.three)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_60.three))))) (target := row_98.three) (by decide +kernel) hx))
  · simp only [rowRule,weights98 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_97.five)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_54.five)))) (.mul (.lit ⟨[-22,-3],[35,5]⟩) (.mul (.lit row_2.unit) (.lit row_42.five)))) (.mul (.lit ⟨[15,2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_31.five)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_60.five))))) (target := row_98.five) (by decide +kernel) hx))

private theorem weights99 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-2,-2,-1] 2 z vs = value x (⟨[1],[31,5]⟩ : Fraction) * z + value x (⟨[-6,-1],[31,5]⟩ : Fraction) * vs 0 + value x (⟨[12,2],[31,5]⟩ : Fraction) * vs 1 + value x (⟨[13,2],[31,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[31,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-2,-2,-2,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-2,-2,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat99 (x : ℝ) (hx : 0 ≤ x) : node99 (x+7) = render x row_99 := by
  unfold node99
  rw [flat66 x hx, flat1 x hx, flat67 x hx, flat19 x hx, flat30 x hx, flat23 x hx, flat2 x hx, flat64 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights99 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[31,5]⟩) (.lit row_66.unit)) (.mul (.lit ⟨[-6,-1],[31,5]⟩) (.mul (.lit row_1.unit) (.lit row_67.unit)))) (.mul (.lit ⟨[12,2],[31,5]⟩) (.mul (.lit row_19.unit) (.lit row_30.unit)))) (.mul (.lit ⟨[13,2],[31,5]⟩) (.mul (.lit row_2.unit) (.lit row_23.unit)))) (.mul (.lit ⟨[-7,-1],[31,5]⟩) (.mul (.lit row_0.unit) (.lit row_64.unit))))) (target := row_99.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights99 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[31,5]⟩) (.lit row_66.three)) (.mul (.lit ⟨[-6,-1],[31,5]⟩) (.mul (.lit row_1.unit) (.lit row_67.three)))) (.mul (.lit ⟨[12,2],[31,5]⟩) (.mul (.lit row_19.unit) (.lit row_30.three)))) (.mul (.lit ⟨[13,2],[31,5]⟩) (.mul (.lit row_2.unit) (.lit row_23.three)))) (.mul (.lit ⟨[-7,-1],[31,5]⟩) (.mul (.lit row_0.unit) (.lit row_64.three))))) (target := row_99.three) (by decide +kernel) hx))
  · simp only [rowRule,weights99 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[31,5]⟩) (.lit row_66.five)) (.mul (.lit ⟨[-6,-1],[31,5]⟩) (.mul (.lit row_1.unit) (.lit row_67.five)))) (.mul (.lit ⟨[12,2],[31,5]⟩) (.mul (.lit row_19.unit) (.lit row_30.five)))) (.mul (.lit ⟨[13,2],[31,5]⟩) (.mul (.lit row_2.unit) (.lit row_23.five)))) (.mul (.lit ⟨[-7,-1],[31,5]⟩) (.mul (.lit row_0.unit) (.lit row_64.five))))) (target := row_99.five) (by decide +kernel) hx))

theorem flat100 (x : ℝ) (hx : 0 ≤ x) : node100 (x+7) = render x row_100 := by
  exact flat70 x hx

private theorem weights101 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-2,-2,-2,-1] 2 z vs = value x (⟨[1],[25,4]⟩ : Fraction) * z + value x (⟨[-6,-1],[25,4]⟩ : Fraction) * vs 0 + value x (⟨[12,2],[25,4]⟩ : Fraction) * vs 1 + value x (⟨[7,1],[25,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-2,-2,-1] + ∑ j : Fin 3, factor (x+7) [-2,-2,-2,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat101 (x : ℝ) (hx : 0 ≤ x) : node101 (x+7) = render x row_101 := by
  unfold node101
  rw [flat1 x hx, flat30 x hx, flat19 x hx, flat2 x hx, flat23 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights101 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-6,-1],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.unit)))) (.mul (.lit ⟨[12,2],[25,4]⟩) (.mul (.lit row_19.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[7,1],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.unit))))) (target := row_101.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights101 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-6,-1],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.three)))) (.mul (.lit ⟨[12,2],[25,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.three))))) (target := row_101.three) (by decide +kernel) hx))
  · simp only [rowRule,weights101 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[25,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-6,-1],[25,4]⟩) (.mul (.lit row_1.unit) (.lit row_30.five)))) (.mul (.lit ⟨[12,2],[25,4]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[25,4]⟩) (.mul (.lit row_0.unit) (.lit row_23.five))))) (target := row_101.five) (by decide +kernel) hx))

private theorem weights102 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-2,-2,-1,-2,-1] 0 z vs = value x (⟨[1],[32,5]⟩ : Fraction) * z + value x (⟨[26,4],[32,5]⟩ : Fraction) * vs 0 + value x (⟨[-20,-3],[32,5]⟩ : Fraction) * vs 1 + value x (⟨[13,2],[32,5]⟩ : Fraction) * vs 2 + value x (⟨[-7,-1],[32,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-2,-1,-2,-1] + ∑ j : Fin 4, factor (x+7) [-2,-2,-1,-2,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat102 (x : ℝ) (hx : 0 ≤ x) : node102 (x+7) = render x row_102 := by
  unfold node102
  rw [flat99 x hx, flat1 x hx, flat100 x hx, flat19 x hx, flat51 x hx, flat69 x hx, flat2 x hx, flat101 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights102 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[32,5]⟩) (.lit row_99.unit)) (.mul (.lit ⟨[26,4],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_100.unit)))) (.mul (.lit ⟨[-20,-3],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_51.unit)))) (.mul (.lit ⟨[13,2],[32,5]⟩) (.mul (.lit row_2.unit) (.lit row_69.unit)))) (.mul (.lit ⟨[-7,-1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_101.unit))))) (target := row_102.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights102 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[32,5]⟩) (.lit row_99.three)) (.mul (.lit ⟨[26,4],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_100.three)))) (.mul (.lit ⟨[-20,-3],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_51.three)))) (.mul (.lit ⟨[13,2],[32,5]⟩) (.mul (.lit row_2.unit) (.lit row_69.three)))) (.mul (.lit ⟨[-7,-1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_101.three))))) (target := row_102.three) (by decide +kernel) hx))
  · simp only [rowRule,weights102 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[32,5]⟩) (.lit row_99.five)) (.mul (.lit ⟨[26,4],[32,5]⟩) (.mul (.lit row_1.unit) (.lit row_100.five)))) (.mul (.lit ⟨[-20,-3],[32,5]⟩) (.mul (.lit row_19.unit) (.lit row_51.five)))) (.mul (.lit ⟨[13,2],[32,5]⟩) (.mul (.lit row_2.unit) (.lit row_69.five)))) (.mul (.lit ⟨[-7,-1],[32,5]⟩) (.mul (.lit row_0.unit) (.lit row_101.five))))) (target := row_102.five) (by decide +kernel) hx))

private theorem weights103 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-2,-1,-2,-1] 4 z vs = value x (⟨[1],[33,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[33,5]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[33,5]⟩ : Fraction) * vs 1 + value x (⟨[-20,-3],[33,5]⟩ : Fraction) * vs 2 + value x (⟨[26,4],[33,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [-1,-2,-1,-2,-1] + ∑ j : Fin 4, factor (x+7) [-1,-2,-1,-2,-1] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat103 (x : ℝ) (hx : 0 ≤ x) : node103 (x+7) = render x row_103 := by
  unfold node103
  rw [flat102 x hx, flat0 x hx, flat100 x hx, flat2 x hx, flat51 x hx, flat31 x hx, flat70 x hx]
  apply rowEq
  · simp only [rowRule,weights103 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_102.unit)) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_100.unit)))) (.mul (.lit ⟨[13,2],[33,5]⟩) (.mul (.lit row_2.unit) (.lit row_51.unit)))) (.mul (.lit ⟨[-20,-3],[33,5]⟩) (.mul (.lit row_2.unit) (.lit row_31.unit)))) (.mul (.lit ⟨[26,4],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_70.unit))))) (target := row_103.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights103 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_102.three)) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_100.three)))) (.mul (.lit ⟨[13,2],[33,5]⟩) (.mul (.lit row_2.unit) (.lit row_51.three)))) (.mul (.lit ⟨[-20,-3],[33,5]⟩) (.mul (.lit row_2.unit) (.lit row_31.three)))) (.mul (.lit ⟨[26,4],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_70.three))))) (target := row_103.three) (by decide +kernel) hx))
  · simp only [rowRule,weights103 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[33,5]⟩) (.lit row_102.five)) (.mul (.lit ⟨[-7,-1],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_100.five)))) (.mul (.lit ⟨[13,2],[33,5]⟩) (.mul (.lit row_2.unit) (.lit row_51.five)))) (.mul (.lit ⟨[-20,-3],[33,5]⟩) (.mul (.lit row_2.unit) (.lit row_31.five)))) (.mul (.lit ⟨[26,4],[33,5]⟩) (.mul (.lit row_0.unit) (.lit row_70.five))))) (target := row_103.five) (by decide +kernel) hx))

private theorem weights104 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-2,-1,-2,0] 2 z vs = value x (⟨[1],[34,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[34,5]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[34,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[34,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[34,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-2,-1,-2,0] + ∑ j : Fin 4, factor (x+7) [-1,-2,-1,-2,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat104 (x : ℝ) (hx : 0 ≤ x) : node104 (x+7) = render x row_104 := by
  unfold node104
  rw [flat103 x hx, flat0 x hx, flat52 x hx, flat2 x hx, flat33 x hx, flat31 x hx, flat3 x hx, flat70 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights104 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_103.unit)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.unit)))) (.mul (.lit ⟨[13,2],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_33.unit)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_31.unit)))) (.mul (.lit ⟨[-8,-1],[34,5]⟩) (.mul (.lit row_32.unit) (.lit row_70.unit))))) (target := row_104.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights104 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_103.three)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.three)))) (.mul (.lit ⟨[13,2],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_33.three)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_31.three)))) (.mul (.lit ⟨[-8,-1],[34,5]⟩) (.mul (.lit row_32.unit) (.lit row_70.three))))) (target := row_104.three) (by decide +kernel) hx))
  · simp only [rowRule,weights104 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[34,5]⟩) (.lit row_103.five)) (.mul (.lit ⟨[-7,-1],[34,5]⟩) (.mul (.lit row_0.unit) (.lit row_52.five)))) (.mul (.lit ⟨[13,2],[34,5]⟩) (.mul (.lit row_2.unit) (.lit row_33.five)))) (.mul (.lit ⟨[14,2],[34,5]⟩) (.mul (.lit row_3.unit) (.lit row_31.five)))) (.mul (.lit ⟨[-8,-1],[34,5]⟩) (.mul (.lit row_32.unit) (.lit row_70.five))))) (target := row_104.five) (by decide +kernel) hx))

private theorem weights105 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [0,-2,0] 2 z vs = value x (⟨[1],[22,3]⟩ : Fraction) * z + value x (⟨[-8,-1],[22,3]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[22,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,-2,0] + ∑ j : Fin 2, factor (x+7) [0,-2,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat105 (x : ℝ) (hx : 0 ≤ x) : node105 (x+7) = render x row_105 := by
  unfold node105
  rw [flat33 x hx, flat32 x hx, flat3 x hx, flat25 x hx]
  apply rowEq
  · simp only [rowRule,weights105 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_33.unit)) (.mul (.lit ⟨[-8,-1],[22,3]⟩) (.mul (.lit row_32.unit) (.lit row_3.unit)))) (.mul (.lit ⟨[14,2],[22,3]⟩) (.mul (.lit row_25.unit) (.lit row_32.unit))))) (target := row_105.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights105 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_33.three)) (.mul (.lit ⟨[-8,-1],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[14,2],[22,3]⟩) (.lit qZero)))) (target := row_105.three) (by decide +kernel) hx))
  · simp only [rowRule,weights105 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_33.five)) (.mul (.lit ⟨[-8,-1],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[14,2],[22,3]⟩) (.lit qZero)))) (target := row_105.five) (by decide +kernel) hx))

theorem flat106 (x : ℝ) (hx : 0 ≤ x) : node106 (x+7) = render x row_106 := by
  exact flat105 x hx

private theorem weights107 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-2,0] 2 z vs = value x (⟨[1],[21,3]⟩ : Fraction) * z + value x (⟨[-7,-1],[21,3]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[21,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-2,0] + ∑ j : Fin 2, factor (x+7) [-1,-2,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat107 (x : ℝ) (hx : 0 ≤ x) : node107 (x+7) = render x row_107 := by
  unfold node107
  rw [flat31 x hx, flat0 x hx, flat3 x hx, flat2 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights107 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_31.unit)) (.mul (.lit ⟨[-7,-1],[21,3]⟩) (.mul (.lit row_0.unit) (.lit row_3.unit)))) (.mul (.lit ⟨[13,2],[21,3]⟩) (.mul (.lit row_2.unit) (.lit row_32.unit))))) (target := row_107.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights107 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_31.three)) (.mul (.lit ⟨[-7,-1],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[13,2],[21,3]⟩) (.lit qZero)))) (target := row_107.three) (by decide +kernel) hx))
  · simp only [rowRule,weights107 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_31.five)) (.mul (.lit ⟨[-7,-1],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[13,2],[21,3]⟩) (.lit qZero)))) (target := row_107.five) (by decide +kernel) hx))

private theorem weights108 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-2,0,-2,0] 0 z vs = value x (⟨[1],[35,5]⟩ : Fraction) * z + value x (⟨[28,4],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[-22,-3],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[14,2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-2,0,-2,0] + ∑ j : Fin 4, factor (x+7) [-1,-2,0,-2,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat108 (x : ℝ) (hx : 0 ≤ x) : node108 (x+7) = render x row_108 := by
  unfold node108
  rw [flat104 x hx, flat0 x hx, flat58 x hx, flat2 x hx, flat106 x hx, flat107 x hx, flat3 x hx, flat56 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights108 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_104.unit)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_58.unit)))) (.mul (.lit ⟨[-22,-3],[35,5]⟩) (.mul (.lit row_2.unit) (.lit row_106.unit)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_107.unit)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_56.unit))))) (target := row_108.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights108 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_104.three)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_58.three)))) (.mul (.lit ⟨[-22,-3],[35,5]⟩) (.mul (.lit row_2.unit) (.lit row_106.three)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_107.three)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_56.three))))) (target := row_108.three) (by decide +kernel) hx))
  · simp only [rowRule,weights108 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_104.five)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_58.five)))) (.mul (.lit ⟨[-22,-3],[35,5]⟩) (.mul (.lit row_2.unit) (.lit row_106.five)))) (.mul (.lit ⟨[14,2],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_107.five)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_56.five))))) (target := row_108.five) (by decide +kernel) hx))

private theorem weights109 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-2,-1,0] 0 z vs = value x (⟨[1],[35,5]⟩ : Fraction) * z + value x (⟨[28,4],[35,5]⟩ : Fraction) * vs 0 + value x (⟨[-21,-3],[35,5]⟩ : Fraction) * vs 1 + value x (⟨[15,2],[35,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[35,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-1,-2,-1,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-2,-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat109 (x : ℝ) (hx : 0 ≤ x) : node109 (x+7) = render x row_109 := by
  unfold node109
  rw [flat89 x hx, flat0 x hx, flat59 x hx, flat3 x hx, flat28 x hx, flat27 x hx, flat34 x hx, flat52 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights109 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_89.unit)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_59.unit)))) (.mul (.lit ⟨[-21,-3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[15,2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_27.unit)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_52.unit))))) (target := row_109.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights109 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_89.three)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_59.three)))) (.mul (.lit ⟨[-21,-3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.three)))) (.mul (.lit ⟨[15,2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_27.three)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_52.three))))) (target := row_109.three) (by decide +kernel) hx))
  · simp only [rowRule,weights109 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[35,5]⟩) (.lit row_89.five)) (.mul (.lit ⟨[28,4],[35,5]⟩) (.mul (.lit row_0.unit) (.lit row_59.five)))) (.mul (.lit ⟨[-21,-3],[35,5]⟩) (.mul (.lit row_3.unit) (.lit row_28.five)))) (.mul (.lit ⟨[15,2],[35,5]⟩) (.mul (.lit row_34.unit) (.lit row_27.five)))) (.mul (.lit ⟨[-8,-1],[35,5]⟩) (.mul (.lit row_32.unit) (.lit row_52.five))))) (target := row_109.five) (by decide +kernel) hx))

theorem flat110 (x : ℝ) (hx : 0 ≤ x) : node110 (x+7) = render x row_110 := by
  exact flat40 x hx

private theorem weights111 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,0,0] 2 z vs = value x (⟨[1],[23,3]⟩ : Fraction) * z + value x (⟨[-7,-1],[23,3]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[23,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,0,0] + ∑ j : Fin 2, factor (x+7) [-1,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat111 (x : ℝ) (hx : 0 ≤ x) : node111 (x+7) = render x row_111 := by
  unfold node111
  rw [flat36 x hx, flat0 x hx, flat37 x hx, flat38 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights111 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_36.unit)) (.mul (.lit ⟨[-7,-1],[23,3]⟩) (.mul (.lit row_0.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[15,2],[23,3]⟩) (.mul (.lit row_38.unit) (.lit row_32.unit))))) (target := row_111.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights111 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_36.three)) (.mul (.lit ⟨[-7,-1],[23,3]⟩) (.lit qZero))) (.mul (.lit ⟨[15,2],[23,3]⟩) (.lit qZero)))) (target := row_111.three) (by decide +kernel) hx))
  · simp only [rowRule,weights111 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_36.five)) (.mul (.lit ⟨[-7,-1],[23,3]⟩) (.lit qZero))) (.mul (.lit ⟨[15,2],[23,3]⟩) (.lit qZero)))) (target := row_111.five) (by decide +kernel) hx))

private theorem weights112 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,0,0,0] 3 z vs = value x (⟨[-1],[31,4]⟩ : Fraction) * z + value x (⟨[7,1],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[-15,-2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[23,3],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,0,0,0] + ∑ j : Fin 3, factor (x+7) [-1,0,0,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat112 (x : ℝ) (hx : 0 ≤ x) : node112 (x+7) = render x row_112 := by
  unfold node112
  rw [flat0 x hx, flat110 x hx, flat38 x hx, flat37 x hx, flat111 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights112 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[-15,-2],[31,4]⟩) (.mul (.lit row_38.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.unit))))) (target := row_112.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights112 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.three)))) (.mul (.lit ⟨[-15,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.three))))) (target := row_112.three) (by decide +kernel) hx))
  · simp only [rowRule,weights112 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.five)))) (.mul (.lit ⟨[-15,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.five))))) (target := row_112.five) (by decide +kernel) hx))

private theorem weights113 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,0,0,0] 2 z vs = value x (⟨[1],[31,4]⟩ : Fraction) * z + value x (⟨[-7,-1],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,0,0,0] + ∑ j : Fin 3, factor (x+7) [-1,0,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat113 (x : ℝ) (hx : 0 ≤ x) : node113 (x+7) = render x row_113 := by
  unfold node113
  rw [flat0 x hx, flat110 x hx, flat38 x hx, flat37 x hx, flat111 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights113 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[15,2],[31,4]⟩) (.mul (.lit row_38.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.unit))))) (target := row_113.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights113 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.three)))) (.mul (.lit ⟨[15,2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.three))))) (target := row_113.three) (by decide +kernel) hx))
  · simp only [rowRule,weights113 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-7,-1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.five)))) (.mul (.lit ⟨[15,2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.five))))) (target := row_113.five) (by decide +kernel) hx))

private theorem weights114 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,0,0,0] 1 z vs = value x (⟨[-1],[31,4]⟩ : Fraction) * z + value x (⟨[7,1],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[-8,-1],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,0,0,0] + ∑ j : Fin 3, factor (x+7) [-1,0,0,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat114 (x : ℝ) (hx : 0 ≤ x) : node114 (x+7) = render x row_114 := by
  unfold node114
  rw [flat0 x hx, flat110 x hx, flat38 x hx, flat37 x hx, flat111 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights114 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[16,2],[31,4]⟩) (.mul (.lit row_38.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[-8,-1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.unit))))) (target := row_114.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights114 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.three)))) (.mul (.lit ⟨[16,2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.three))))) (target := row_114.three) (by decide +kernel) hx))
  · simp only [rowRule,weights114 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.five)))) (.mul (.lit ⟨[16,2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.five))))) (target := row_114.five) (by decide +kernel) hx))

theorem flat115 (x : ℝ) (hx : 0 ≤ x) : node115 (x+7) = render x row_115 := by
  exact flat43 x hx

private theorem weights116 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,-1,0] 3 z vs = value x (⟨[-1],[31,4]⟩ : Fraction) * z + value x (⟨[8,1],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[23,3],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,-1,0] + ∑ j : Fin 3, factor (x+7) [0,0,-1,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat116 (x : ℝ) (hx : 0 ≤ x) : node116 (x+7) = render x row_116 := by
  unfold node116
  rw [flat32 x hx, flat115 x hx, flat35 x hx, flat34 x hx, flat39 x hx]
  apply rowEq
  · simp only [rowRule,weights116 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_115.unit)))) (.mul (.lit ⟨[-16,-2],[31,4]⟩) (.mul (.lit row_35.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.unit))))) (target := row_116.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights116 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_115.three)))) (.mul (.lit ⟨[-16,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.three))))) (target := row_116.three) (by decide +kernel) hx))
  · simp only [rowRule,weights116 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_115.five)))) (.mul (.lit ⟨[-16,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.five))))) (target := row_116.five) (by decide +kernel) hx))

private theorem weights117 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,0,0,0] 0 z vs = value x (⟨[1],[31,4]⟩ : Fraction) * z + value x (⟨[24,3],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,0,0,0] + ∑ j : Fin 3, factor (x+7) [-1,0,0,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat117 (x : ℝ) (hx : 0 ≤ x) : node117 (x+7) = render x row_117 := by
  unfold node117
  rw [flat0 x hx, flat110 x hx, flat38 x hx, flat37 x hx, flat111 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights117 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[24,3],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[-16,-2],[31,4]⟩) (.mul (.lit row_38.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.unit))))) (target := row_117.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights117 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[24,3],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.three)))) (.mul (.lit ⟨[-16,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.three))))) (target := row_117.three) (by decide +kernel) hx))
  · simp only [rowRule,weights117 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[24,3],[31,4]⟩) (.mul (.lit row_0.unit) (.lit row_110.five)))) (.mul (.lit ⟨[-16,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_111.five))))) (target := row_117.five) (by decide +kernel) hx))

private theorem weights118 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,0,0] 3 z vs = value x (⟨[-1],[32,4]⟩ : Fraction) * z + value x (⟨[8,1],[32,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[32,4]⟩ : Fraction) * vs 1 + value x (⟨[24,3],[32,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,0,0] + ∑ j : Fin 3, factor (x+7) [0,0,0,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat118 (x : ℝ) (hx : 0 ≤ x) : node118 (x+7) = render x row_118 := by
  unfold node118
  rw [flat32 x hx, flat110 x hx, flat35 x hx, flat37 x hx, flat40 x hx]
  apply rowEq
  · simp only [rowRule,weights118 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[-16,-2],[32,4]⟩) (.mul (.lit row_35.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[24,3],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.unit))))) (target := row_118.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights118 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_110.three)))) (.mul (.lit ⟨[-16,-2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[24,3],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.three))))) (target := row_118.three) (by decide +kernel) hx))
  · simp only [rowRule,weights118 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_110.five)))) (.mul (.lit ⟨[-16,-2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[24,3],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.five))))) (target := row_118.five) (by decide +kernel) hx))

private theorem weights119 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,0,0] 2 z vs = value x (⟨[1],[32,4]⟩ : Fraction) * z + value x (⟨[-8,-1],[32,4]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[32,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[32,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0,0] + ∑ j : Fin 3, factor (x+7) [0,0,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat119 (x : ℝ) (hx : 0 ≤ x) : node119 (x+7) = render x row_119 := by
  unfold node119
  rw [flat32 x hx, flat110 x hx, flat35 x hx, flat37 x hx, flat40 x hx]
  apply rowEq
  · simp only [rowRule,weights119 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[16,2],[32,4]⟩) (.mul (.lit row_35.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.unit))))) (target := row_119.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights119 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_110.three)))) (.mul (.lit ⟨[16,2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.three))))) (target := row_119.three) (by decide +kernel) hx))
  · simp only [rowRule,weights119 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_110.five)))) (.mul (.lit ⟨[16,2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.five))))) (target := row_119.five) (by decide +kernel) hx))

private theorem weights120 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,-1,0,0] 2 z vs = value x (⟨[1],[31,4]⟩ : Fraction) * z + value x (⟨[-8,-1],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[15,2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,-1,0,0] + ∑ j : Fin 3, factor (x+7) [0,-1,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat120 (x : ℝ) (hx : 0 ≤ x) : node120 (x+7) = render x row_120 := by
  unfold node120
  rw [flat32 x hx, flat39 x hx, flat34 x hx, flat37 x hx, flat43 x hx]
  apply rowEq
  · simp only [rowRule,weights120 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[15,2],[31,4]⟩) (.mul (.lit row_34.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_43.unit))))) (target := row_120.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights120 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.three)))) (.mul (.lit ⟨[15,2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_43.three))))) (target := row_120.three) (by decide +kernel) hx))
  · simp only [rowRule,weights120 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[-8,-1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.five)))) (.mul (.lit ⟨[15,2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_43.five))))) (target := row_120.five) (by decide +kernel) hx))

theorem flat121 (x : ℝ) (hx : 0 ≤ x) : node121 (x+7) = render x row_121 := by
  exact flat120 x hx

private theorem weights122 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,0,-1,1] 1 z vs = value x (⟨[-1],[32,4]⟩ : Fraction) * z + value x (⟨[8,1],[32,4]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[32,4]⟩ : Fraction) * vs 1 + value x (⟨[-9,-1],[32,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0,-1,1] + ∑ j : Fin 3, factor (x+7) [0,0,-1,1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat122 (x : ℝ) (hx : 0 ≤ x) : node122 (x+7) = render x row_122 := by
  unfold node122
  rw [flat32 x hx, flat45 x hx, flat35 x hx, flat39 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights122 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_45.unit)))) (.mul (.lit ⟨[16,2],[32,4]⟩) (.mul (.lit row_35.unit) (.lit row_35.unit)))) (.mul (.lit ⟨[-9,-1],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_39.unit))))) (target := row_122.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights122 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_45.three)))) (.mul (.lit ⟨[16,2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_39.three))))) (target := row_122.three) (by decide +kernel) hx))
  · simp only [rowRule,weights122 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_45.five)))) (.mul (.lit ⟨[16,2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[-9,-1],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_39.five))))) (target := row_122.five) (by decide +kernel) hx))

private theorem weights123 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [0,1] 0 z vs = value x (⟨[1],[17,2]⟩ : Fraction) * z + value x (⟨[9,1],[17,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,1] + ∑ j : Fin 1, factor (x+7) [0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat123 (x : ℝ) (hx : 0 ≤ x) : node123 (x+7) = value x row_123.unit := by
  unfold node123
  rw [flat32 x hx, flat44 x hx]
  simp only [rowRule,weights123 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[17,2]⟩) (.lit qZero)) (.mul (.lit ⟨[9,1],[17,2]⟩) (.mul (.lit row_32.unit) (.lit row_44.unit))))) (target := row_123.unit) (by decide +kernel) hx))

private theorem weights124 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,-1,0,1] 0 z vs = value x (⟨[1],[32,4]⟩ : Fraction) * z + value x (⟨[24,3],[32,4]⟩ : Fraction) * vs 0 + value x (⟨[-17,-2],[32,4]⟩ : Fraction) * vs 1 + value x (⟨[9,1],[32,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [0,-1,0,1] + ∑ j : Fin 3, factor (x+7) [0,-1,0,1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat124 (x : ℝ) (hx : 0 ≤ x) : node124 (x+7) = render x row_124 := by
  unfold node124
  rw [flat32 x hx, flat40 x hx, flat34 x hx, flat123 x hx, flat43 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights124 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[24,3],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[-17,-2],[32,4]⟩) (.mul (.lit row_34.unit) (.lit row_123.unit)))) (.mul (.lit ⟨[9,1],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_43.unit))))) (target := row_124.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights124 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[24,3],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.three)))) (.mul (.lit ⟨[-17,-2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_43.three))))) (target := row_124.three) (by decide +kernel) hx))
  · simp only [rowRule,weights124 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[32,4]⟩) (.lit qZero)) (.mul (.lit ⟨[24,3],[32,4]⟩) (.mul (.lit row_32.unit) (.lit row_40.five)))) (.mul (.lit ⟨[-17,-2],[32,4]⟩) (.lit qZero))) (.mul (.lit ⟨[9,1],[32,4]⟩) (.mul (.lit row_44.unit) (.lit row_43.five))))) (target := row_124.five) (by decide +kernel) hx))

private theorem weights125 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [0,-1,0,0] 3 z vs = value x (⟨[-1],[31,4]⟩ : Fraction) * z + value x (⟨[8,1],[31,4]⟩ : Fraction) * vs 0 + value x (⟨[-15,-2],[31,4]⟩ : Fraction) * vs 1 + value x (⟨[23,3],[31,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,-1,0,0] + ∑ j : Fin 3, factor (x+7) [0,-1,0,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat125 (x : ℝ) (hx : 0 ≤ x) : node125 (x+7) = render x row_125 := by
  unfold node125
  rw [flat32 x hx, flat39 x hx, flat34 x hx, flat37 x hx, flat43 x hx]
  apply rowEq
  · simp only [rowRule,weights125 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[-15,-2],[31,4]⟩) (.mul (.lit row_34.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_43.unit))))) (target := row_125.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights125 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.three)))) (.mul (.lit ⟨[-15,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_43.three))))) (target := row_125.three) (by decide +kernel) hx))
  · simp only [rowRule,weights125 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[31,4]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_39.five)))) (.mul (.lit ⟨[-15,-2],[31,4]⟩) (.lit qZero))) (.mul (.lit ⟨[23,3],[31,4]⟩) (.mul (.lit row_32.unit) (.lit row_43.five))))) (target := row_125.five) (by decide +kernel) hx))

theorem flat126 (x : ℝ) (hx : 0 ≤ x) : node126 (x+7) = render x row_126 := by
  exact flat125 x hx

private theorem weights127 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-1,0] 0 z vs = value x (⟨[1],[29,4]⟩ : Fraction) * z + value x (⟨[22,3],[29,4]⟩ : Fraction) * vs 0 + value x (⟨[-15,-2],[29,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[29,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-1,-1,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat127 (x : ℝ) (hx : 0 ≤ x) : node127 (x+7) = render x row_127 := by
  unfold node127
  rw [flat0 x hx, flat42 x hx, flat3 x hx, flat34 x hx, flat28 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights127 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[22,3],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.unit)))) (.mul (.lit ⟨[-15,-2],[29,4]⟩) (.mul (.lit row_3.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[8,1],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.unit))))) (target := row_127.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights127 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[22,3],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.three)))) (.mul (.lit ⟨[-15,-2],[29,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.three))))) (target := row_127.three) (by decide +kernel) hx))
  · simp only [rowRule,weights127 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[22,3],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.five)))) (.mul (.lit ⟨[-15,-2],[29,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.five))))) (target := row_127.five) (by decide +kernel) hx))

private theorem weights128 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,-1,0] 3 z vs = value x (⟨[-1],[36,5]⟩ : Fraction) * z + value x (⟨[7,1],[36,5]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[36,5]⟩ : Fraction) * vs 1 + value x (⟨[21,3],[36,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[36,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-1,-1,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,-1,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat128 (x : ℝ) (hx : 0 ≤ x) : node128 (x+7) = render x row_128 := by
  unfold node128
  rw [flat77 x hx, flat0 x hx, flat127 x hx, flat3 x hx, flat42 x hx, flat28 x hx, flat34 x hx, flat54 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights128 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[36,5]⟩) (.lit row_77.unit)) (.mul (.lit ⟨[7,1],[36,5]⟩) (.mul (.lit row_0.unit) (.lit row_127.unit)))) (.mul (.lit ⟨[-14,-2],[36,5]⟩) (.mul (.lit row_3.unit) (.lit row_42.unit)))) (.mul (.lit ⟨[21,3],[36,5]⟩) (.mul (.lit row_34.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[8,1],[36,5]⟩) (.mul (.lit row_32.unit) (.lit row_54.unit))))) (target := row_128.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights128 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[36,5]⟩) (.lit row_77.three)) (.mul (.lit ⟨[7,1],[36,5]⟩) (.mul (.lit row_0.unit) (.lit row_127.three)))) (.mul (.lit ⟨[-14,-2],[36,5]⟩) (.mul (.lit row_3.unit) (.lit row_42.three)))) (.mul (.lit ⟨[21,3],[36,5]⟩) (.mul (.lit row_34.unit) (.lit row_28.three)))) (.mul (.lit ⟨[8,1],[36,5]⟩) (.mul (.lit row_32.unit) (.lit row_54.three))))) (target := row_128.three) (by decide +kernel) hx))
  · simp only [rowRule,weights128 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[36,5]⟩) (.lit row_77.five)) (.mul (.lit ⟨[7,1],[36,5]⟩) (.mul (.lit row_0.unit) (.lit row_127.five)))) (.mul (.lit ⟨[-14,-2],[36,5]⟩) (.mul (.lit row_3.unit) (.lit row_42.five)))) (.mul (.lit ⟨[21,3],[36,5]⟩) (.mul (.lit row_34.unit) (.lit row_28.five)))) (.mul (.lit ⟨[8,1],[36,5]⟩) (.mul (.lit row_32.unit) (.lit row_54.five))))) (target := row_128.five) (by decide +kernel) hx))

private theorem weights129 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-1,0] 2 z vs = value x (⟨[1],[22,3]⟩ : Fraction) * z + value x (⟨[-7,-1],[22,3]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[22,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,0] + ∑ j : Fin 2, factor (x+7) [-1,-1,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat129 (x : ℝ) (hx : 0 ≤ x) : node129 (x+7) = render x row_129 := by
  unfold node129
  rw [flat28 x hx, flat0 x hx, flat34 x hx, flat3 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights129 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_28.unit)) (.mul (.lit ⟨[-7,-1],[22,3]⟩) (.mul (.lit row_0.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[14,2],[22,3]⟩) (.mul (.lit row_3.unit) (.lit row_32.unit))))) (target := row_129.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights129 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_28.three)) (.mul (.lit ⟨[-7,-1],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[14,2],[22,3]⟩) (.lit qZero)))) (target := row_129.three) (by decide +kernel) hx))
  · simp only [rowRule,weights129 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[22,3]⟩) (.lit row_28.five)) (.mul (.lit ⟨[-7,-1],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[14,2],[22,3]⟩) (.lit qZero)))) (target := row_129.five) (by decide +kernel) hx))

private theorem weights130 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,0,0] 0 z vs = value x (⟨[1],[30,4]⟩ : Fraction) * z + value x (⟨[23,3],[30,4]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[30,4]⟩ : Fraction) * vs 1 + value x (⟨[8,1],[30,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-1,0,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,0,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat130 (x : ℝ) (hx : 0 ≤ x) : node130 (x+7) = render x row_130 := by
  unfold node130
  rw [flat0 x hx, flat39 x hx, flat3 x hx, flat37 x hx, flat129 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights130 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[23,3],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[-16,-2],[30,4]⟩) (.mul (.lit row_3.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[8,1],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_129.unit))))) (target := row_130.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights130 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[23,3],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_39.three)))) (.mul (.lit ⟨[-16,-2],[30,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_129.three))))) (target := row_130.three) (by decide +kernel) hx))
  · simp only [rowRule,weights130 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[23,3],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_39.five)))) (.mul (.lit ⟨[-16,-2],[30,4]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_129.five))))) (target := row_130.five) (by decide +kernel) hx))

private theorem weights131 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,-1,0] 3 z vs = value x (⟨[-1],[29,4]⟩ : Fraction) * z + value x (⟨[7,1],[29,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[29,4]⟩ : Fraction) * vs 1 + value x (⟨[21,3],[29,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,-1,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,-1,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat131 (x : ℝ) (hx : 0 ≤ x) : node131 (x+7) = render x row_131 := by
  unfold node131
  rw [flat0 x hx, flat42 x hx, flat3 x hx, flat34 x hx, flat28 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights131 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.unit)))) (.mul (.lit ⟨[-14,-2],[29,4]⟩) (.mul (.lit row_3.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[21,3],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.unit))))) (target := row_131.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights131 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.three)))) (.mul (.lit ⟨[-14,-2],[29,4]⟩) (.lit qZero))) (.mul (.lit ⟨[21,3],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.three))))) (target := row_131.three) (by decide +kernel) hx))
  · simp only [rowRule,weights131 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[29,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[29,4]⟩) (.mul (.lit row_0.unit) (.lit row_42.five)))) (.mul (.lit ⟨[-14,-2],[29,4]⟩) (.lit qZero))) (.mul (.lit ⟨[21,3],[29,4]⟩) (.mul (.lit row_32.unit) (.lit row_28.five))))) (target := row_131.five) (by decide +kernel) hx))

private theorem weights132 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,-1,0,0] 2 z vs = value x (⟨[1],[37,5]⟩ : Fraction) * z + value x (⟨[-7,-1],[37,5]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[37,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[37,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[37,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1,0,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,-1,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat132 (x : ℝ) (hx : 0 ≤ x) : node132 (x+7) = render x row_132 := by
  unfold node132
  rw [flat128 x hx, flat0 x hx, flat130 x hx, flat3 x hx, flat39 x hx, flat28 x hx, flat37 x hx, flat131 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights132 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[37,5]⟩) (.lit row_128.unit)) (.mul (.lit ⟨[-7,-1],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_130.unit)))) (.mul (.lit ⟨[14,2],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[16,2],[37,5]⟩) (.mul (.lit row_37.unit) (.lit row_28.unit)))) (.mul (.lit ⟨[-8,-1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_131.unit))))) (target := row_132.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights132 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[37,5]⟩) (.lit row_128.three)) (.mul (.lit ⟨[-7,-1],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_130.three)))) (.mul (.lit ⟨[14,2],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_39.three)))) (.mul (.lit ⟨[16,2],[37,5]⟩) (.mul (.lit row_37.unit) (.lit row_28.three)))) (.mul (.lit ⟨[-8,-1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_131.three))))) (target := row_132.three) (by decide +kernel) hx))
  · simp only [rowRule,weights132 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[37,5]⟩) (.lit row_128.five)) (.mul (.lit ⟨[-7,-1],[37,5]⟩) (.mul (.lit row_0.unit) (.lit row_130.five)))) (.mul (.lit ⟨[14,2],[37,5]⟩) (.mul (.lit row_3.unit) (.lit row_39.five)))) (.mul (.lit ⟨[16,2],[37,5]⟩) (.mul (.lit row_37.unit) (.lit row_28.five)))) (.mul (.lit ⟨[-8,-1],[37,5]⟩) (.mul (.lit row_32.unit) (.lit row_131.five))))) (target := row_132.five) (by decide +kernel) hx))

private theorem weights133 (x z : ℝ) (hx : 0≤x) (vs : Fin 3 → ℝ) :
    rule (x+7) [-1,-1,0,0] 3 z vs = value x (⟨[-1],[30,4]⟩ : Fraction) * z + value x (⟨[7,1],[30,4]⟩ : Fraction) * vs 0 + value x (⟨[-14,-2],[30,4]⟩ : Fraction) * vs 1 + value x (⟨[22,3],[30,4]⟩ : Fraction) * vs 2 := by
  change (-1:ℝ)^3 * (z / total (x+7) [-1,-1,0,0] + ∑ j : Fin 3, factor (x+7) [-1,-1,0,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_three]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat133 (x : ℝ) (hx : 0 ≤ x) : node133 (x+7) = render x row_133 := by
  unfold node133
  rw [flat0 x hx, flat39 x hx, flat3 x hx, flat37 x hx, flat129 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights133 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_39.unit)))) (.mul (.lit ⟨[-14,-2],[30,4]⟩) (.mul (.lit row_3.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[22,3],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_129.unit))))) (target := row_133.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights133 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_39.three)))) (.mul (.lit ⟨[-14,-2],[30,4]⟩) (.lit qZero))) (.mul (.lit ⟨[22,3],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_129.three))))) (target := row_133.three) (by decide +kernel) hx))
  · simp only [rowRule,weights133 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.mul (.lit ⟨[-1],[30,4]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[30,4]⟩) (.mul (.lit row_0.unit) (.lit row_39.five)))) (.mul (.lit ⟨[-14,-2],[30,4]⟩) (.lit qZero))) (.mul (.lit ⟨[22,3],[30,4]⟩) (.mul (.lit row_32.unit) (.lit row_129.five))))) (target := row_133.five) (by decide +kernel) hx))

private theorem weights134 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,0,0,0] 1 z vs = value x (⟨[-1],[38,5]⟩ : Fraction) * z + value x (⟨[7,1],[38,5]⟩ : Fraction) * vs 0 + value x (⟨[24,3],[38,5]⟩ : Fraction) * vs 1 + value x (⟨[-16,-2],[38,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[38,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,0,0,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,0,0,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat134 (x : ℝ) (hx : 0 ≤ x) : node134 (x+7) = render x row_134 := by
  unfold node134
  rw [flat132 x hx, flat0 x hx, flat117 x hx, flat3 x hx, flat110 x hx, flat129 x hx, flat37 x hx, flat133 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights134 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[38,5]⟩) (.lit row_132.unit)) (.mul (.lit ⟨[7,1],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_117.unit)))) (.mul (.lit ⟨[24,3],[38,5]⟩) (.mul (.lit row_3.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[-16,-2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_129.unit)))) (.mul (.lit ⟨[8,1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_133.unit))))) (target := row_134.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights134 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[38,5]⟩) (.lit row_132.three)) (.mul (.lit ⟨[7,1],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_117.three)))) (.mul (.lit ⟨[24,3],[38,5]⟩) (.mul (.lit row_3.unit) (.lit row_110.three)))) (.mul (.lit ⟨[-16,-2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_129.three)))) (.mul (.lit ⟨[8,1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_133.three))))) (target := row_134.three) (by decide +kernel) hx))
  · simp only [rowRule,weights134 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[38,5]⟩) (.lit row_132.five)) (.mul (.lit ⟨[7,1],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_117.five)))) (.mul (.lit ⟨[24,3],[38,5]⟩) (.mul (.lit row_3.unit) (.lit row_110.five)))) (.mul (.lit ⟨[-16,-2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_129.five)))) (.mul (.lit ⟨[8,1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_133.five))))) (target := row_134.five) (by decide +kernel) hx))

theorem flat135 (x : ℝ) (hx : 0 ≤ x) : node135 (x+7) = render x row_135 := by
  exact flat118 x hx

private theorem weights136 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,0,0,0,0] 0 z vs = value x (⟨[1],[39,5]⟩ : Fraction) * z + value x (⟨[32,4],[39,5]⟩ : Fraction) * vs 0 + value x (⟨[-24,-3],[39,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[39,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[39,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,0,0,0,0] + ∑ j : Fin 4, factor (x+7) [-1,0,0,0,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat136 (x : ℝ) (hx : 0 ≤ x) : node136 (x+7) = render x row_136 := by
  unfold node136
  rw [flat134 x hx, flat0 x hx, flat135 x hx, flat38 x hx, flat110 x hx, flat111 x hx, flat37 x hx, flat112 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights136 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_134.unit)) (.mul (.lit ⟨[32,4],[39,5]⟩) (.mul (.lit row_0.unit) (.lit row_135.unit)))) (.mul (.lit ⟨[-24,-3],[39,5]⟩) (.mul (.lit row_38.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_111.unit)))) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_112.unit))))) (target := row_136.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights136 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_134.three)) (.mul (.lit ⟨[32,4],[39,5]⟩) (.mul (.lit row_0.unit) (.lit row_135.three)))) (.mul (.lit ⟨[-24,-3],[39,5]⟩) (.mul (.lit row_38.unit) (.lit row_110.three)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_111.three)))) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_112.three))))) (target := row_136.three) (by decide +kernel) hx))
  · simp only [rowRule,weights136 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_134.five)) (.mul (.lit ⟨[32,4],[39,5]⟩) (.mul (.lit row_0.unit) (.lit row_135.five)))) (.mul (.lit ⟨[-24,-3],[39,5]⟩) (.mul (.lit row_38.unit) (.lit row_110.five)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_37.unit) (.lit row_111.five)))) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_112.five))))) (target := row_136.five) (by decide +kernel) hx))

private theorem weights137 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,0,0] 4 z vs = value x (⟨[1],[40,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[-24,-3],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[32,4],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [0,0,0,0,0] + ∑ j : Fin 4, factor (x+7) [0,0,0,0,0] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat137 (x : ℝ) (hx : 0 ≤ x) : node137 (x+7) = render x row_137 := by
  unfold node137
  rw [flat136 x hx, flat32 x hx, flat135 x hx, flat35 x hx, flat110 x hx, flat40 x hx, flat37 x hx, flat118 x hx]
  apply rowEq
  · simp only [rowRule,weights137 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_136.unit)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.unit)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[-24,-3],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.unit))))) (target := row_137.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights137 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_136.three)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.three)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.three)))) (.mul (.lit ⟨[-24,-3],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.three)))) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.three))))) (target := row_137.three) (by decide +kernel) hx))
  · simp only [rowRule,weights137 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_136.five)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.five)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.five)))) (.mul (.lit ⟨[-24,-3],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.five)))) (.mul (.lit ⟨[32,4],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.five))))) (target := row_137.five) (by decide +kernel) hx))

private theorem weights138 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,0,0] 3 z vs = value x (⟨[-1],[40,5]⟩ : Fraction) * z + value x (⟨[8,1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[-16,-2],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[24,3],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[8,1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^3 * (z / total (x+7) [0,0,0,0,0] + ∑ j : Fin 4, factor (x+7) [0,0,0,0,0] 3 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat138 (x : ℝ) (hx : 0 ≤ x) : node138 (x+7) = render x row_138 := by
  unfold node138
  rw [flat136 x hx, flat32 x hx, flat135 x hx, flat35 x hx, flat110 x hx, flat40 x hx, flat37 x hx, flat118 x hx]
  apply rowEq
  · simp only [rowRule,weights138 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_136.unit)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.unit)))) (.mul (.lit ⟨[-16,-2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.unit))))) (target := row_138.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights138 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_136.three)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.three)))) (.mul (.lit ⟨[-16,-2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.three)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.three)))) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.three))))) (target := row_138.three) (by decide +kernel) hx))
  · simp only [rowRule,weights138 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[-1],[40,5]⟩) (.lit row_136.five)) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.five)))) (.mul (.lit ⟨[-16,-2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.five)))) (.mul (.lit ⟨[24,3],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.five)))) (.mul (.lit ⟨[8,1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.five))))) (target := row_138.five) (by decide +kernel) hx))

private theorem weights139 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [-1,-1,0,0,0] 0 z vs = value x (⟨[1],[38,5]⟩ : Fraction) * z + value x (⟨[31,4],[38,5]⟩ : Fraction) * vs 0 + value x (⟨[-24,-3],[38,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[38,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[38,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-1,0,0,0] + ∑ j : Fin 4, factor (x+7) [-1,-1,0,0,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat139 (x : ℝ) (hx : 0 ≤ x) : node139 (x+7) = render x row_139 := by
  unfold node139
  rw [flat132 x hx, flat0 x hx, flat117 x hx, flat3 x hx, flat110 x hx, flat129 x hx, flat37 x hx, flat133 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights139 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_132.unit)) (.mul (.lit ⟨[31,4],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_117.unit)))) (.mul (.lit ⟨[-24,-3],[38,5]⟩) (.mul (.lit row_3.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[16,2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_129.unit)))) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_133.unit))))) (target := row_139.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights139 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_132.three)) (.mul (.lit ⟨[31,4],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_117.three)))) (.mul (.lit ⟨[-24,-3],[38,5]⟩) (.mul (.lit row_3.unit) (.lit row_110.three)))) (.mul (.lit ⟨[16,2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_129.three)))) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_133.three))))) (target := row_139.three) (by decide +kernel) hx))
  · simp only [rowRule,weights139 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[38,5]⟩) (.lit row_132.five)) (.mul (.lit ⟨[31,4],[38,5]⟩) (.mul (.lit row_0.unit) (.lit row_117.five)))) (.mul (.lit ⟨[-24,-3],[38,5]⟩) (.mul (.lit row_3.unit) (.lit row_110.five)))) (.mul (.lit ⟨[16,2],[38,5]⟩) (.mul (.lit row_37.unit) (.lit row_129.five)))) (.mul (.lit ⟨[-8,-1],[38,5]⟩) (.mul (.lit row_32.unit) (.lit row_133.five))))) (target := row_139.five) (by decide +kernel) hx))

theorem flat140 (x : ℝ) (hx : 0 ≤ x) : node140 (x+7) = render x row_140 := by
  exact flat139 x hx

private theorem weights141 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,-1,0] 4 z vs = value x (⟨[1],[39,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[39,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[39,5]⟩ : Fraction) * vs 1 + value x (⟨[-24,-3],[39,5]⟩ : Fraction) * vs 2 + value x (⟨[31,4],[39,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^4 * (z / total (x+7) [0,0,0,-1,0] + ∑ j : Fin 4, factor (x+7) [0,0,0,-1,0] 4 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat141 (x : ℝ) (hx : 0 ≤ x) : node141 (x+7) = render x row_141 := by
  unfold node141
  rw [flat140 x hx, flat32 x hx, flat126 x hx, flat35 x hx, flat115 x hx, flat40 x hx, flat34 x hx, flat117 x hx]
  apply rowEq
  · simp only [rowRule,weights141 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_140.unit)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_126.unit)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_115.unit)))) (.mul (.lit ⟨[-24,-3],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_117.unit))))) (target := row_141.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights141 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_140.three)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_126.three)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_115.three)))) (.mul (.lit ⟨[-24,-3],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_40.three)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_117.three))))) (target := row_141.three) (by decide +kernel) hx))
  · simp only [rowRule,weights141 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[39,5]⟩) (.lit row_140.five)) (.mul (.lit ⟨[-8,-1],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_126.five)))) (.mul (.lit ⟨[16,2],[39,5]⟩) (.mul (.lit row_35.unit) (.lit row_115.five)))) (.mul (.lit ⟨[-24,-3],[39,5]⟩) (.mul (.lit row_34.unit) (.lit row_40.five)))) (.mul (.lit ⟨[31,4],[39,5]⟩) (.mul (.lit row_32.unit) (.lit row_117.five))))) (target := row_141.five) (by decide +kernel) hx))

theorem flat142 (x : ℝ) (hx : 0 ≤ x) : node142 (x+7) = render x row_142 := by
  exact flat124 x hx

private theorem weights143 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,-1,1] 2 z vs = value x (⟨[1],[40,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[-9,-1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0,-1,1] + ∑ j : Fin 4, factor (x+7) [0,0,0,-1,1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat143 (x : ℝ) (hx : 0 ≤ x) : node143 (x+7) = render x row_143 := by
  unfold node143
  rw [flat141 x hx, flat32 x hx, flat142 x hx, flat35 x hx, flat45 x hx, flat40 x hx, flat117 x hx, flat44 x hx]
  apply rowEq
  · simp only [rowRule,weights143 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_141.unit)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_142.unit)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_45.unit)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_117.unit))))) (target := row_143.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights143 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_141.three)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_142.three)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_45.three)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.three)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_117.three))))) (target := row_143.three) (by decide +kernel) hx))
  · simp only [rowRule,weights143 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_141.five)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_142.five)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_45.five)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_40.five)))) (.mul (.lit ⟨[-9,-1],[40,5]⟩) (.mul (.lit row_44.unit) (.lit row_117.five))))) (target := row_143.five) (by decide +kernel) hx))

private theorem weights144 (x z : ℝ) (hx : 0≤x) (vs : Fin 4 → ℝ) :
    rule (x+7) [0,0,0,0,0] 2 z vs = value x (⟨[1],[40,5]⟩ : Fraction) * z + value x (⟨[-8,-1],[40,5]⟩ : Fraction) * vs 0 + value x (⟨[16,2],[40,5]⟩ : Fraction) * vs 1 + value x (⟨[16,2],[40,5]⟩ : Fraction) * vs 2 + value x (⟨[-8,-1],[40,5]⟩ : Fraction) * vs 3 := by
  change (-1:ℝ)^2 * (z / total (x+7) [0,0,0,0,0] + ∑ j : Fin 4, factor (x+7) [0,0,0,0,0] 2 j.val * vs j) = _
  rw [Fin.sum_univ_four]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat144 (x : ℝ) (hx : 0 ≤ x) : node144 (x+7) = render x row_144 := by
  unfold node144
  rw [flat136 x hx, flat32 x hx, flat135 x hx, flat35 x hx, flat110 x hx, flat40 x hx, flat37 x hx, flat118 x hx]
  apply rowEq
  · simp only [rowRule,weights144 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_136.unit)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.unit)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.unit)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.unit)))) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.unit))))) (target := row_144.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights144 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_136.three)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.three)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.three)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.three)))) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.three))))) (target := row_144.three) (by decide +kernel) hx))
  · simp only [rowRule,weights144 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.add (.add (.mul (.lit ⟨[1],[40,5]⟩) (.lit row_136.five)) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_135.five)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_35.unit) (.lit row_110.five)))) (.mul (.lit ⟨[16,2],[40,5]⟩) (.mul (.lit row_37.unit) (.lit row_40.five)))) (.mul (.lit ⟨[-8,-1],[40,5]⟩) (.mul (.lit row_32.unit) (.lit row_118.five))))) (target := row_144.five) (by decide +kernel) hx))

end A181199.CertifiedPathOracle
