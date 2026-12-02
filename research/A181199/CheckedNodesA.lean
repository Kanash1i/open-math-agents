import NodeCertification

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

theorem flat0 (x : ℝ) (hx : 0 ≤ x) : node0 (x+7) = value x row_0.unit := by
  norm_num [node0,single,baseThree,baseFive,render,row_0,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> ring

theorem flat1 (x : ℝ) (hx : 0 ≤ x) : node1 (x+7) = value x row_1.unit := by
  norm_num [node1,single,baseThree,baseFive,render,row_1,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> ring

private theorem weights2 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-2,-1] 0 z vs = value x (⟨[1],[13,2]⟩ : Fraction) * z + value x (⟨[7,1],[13,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-1] + ∑ j : Fin 1, factor (x+7) [-2,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat2 (x : ℝ) (hx : 0 ≤ x) : node2 (x+7) = value x row_2.unit := by
  unfold node2
  rw [flat1 x hx, flat0 x hx]
  simp only [rowRule,weights2 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[13,2]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[13,2]⟩) (.mul (.lit row_1.unit) (.lit row_0.unit))))) (target := row_2.unit) (by decide +kernel) hx))

private theorem weights3 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-1,-1] 1 z vs = value x (⟨[-1],[14,2]⟩ : Fraction) * z + value x (⟨[7,1],[14,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1] + ∑ j : Fin 1, factor (x+7) [-1,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat3 (x : ℝ) (hx : 0 ≤ x) : node3 (x+7) = value x row_3.unit := by
  unfold node3
  rw [flat0 x hx]
  simp only [rowRule,weights3 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[14,2]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[14,2]⟩) (.mul (.lit row_0.unit) (.lit row_0.unit))))) (target := row_3.unit) (by decide +kernel) hx))

theorem flat4 (x : ℝ) (hx : 0 ≤ x) : node4 (x+7) = render x row_4 := by
  norm_num [node4,single,baseThree,baseFive,render,row_4,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> ring

theorem flat5 (x : ℝ) (hx : 0 ≤ x) : node5 (x+7) = value x row_5.unit := by
  norm_num [node5,single,baseThree,baseFive,render,row_5,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> ring

private theorem weights6 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-4,-4] 1 z vs = value x (⟨[-1],[8,2]⟩ : Fraction) * z + value x (⟨[4,1],[8,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-4,-4] + ∑ j : Fin 1, factor (x+7) [-4,-4] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat6 (x : ℝ) (hx : 0 ≤ x) : node6 (x+7) = value x row_6.unit := by
  unfold node6
  rw [flat5 x hx]
  simp only [rowRule,weights6 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[8,2]⟩) (.lit qZero)) (.mul (.lit ⟨[4,1],[8,2]⟩) (.mul (.lit row_5.unit) (.lit row_5.unit))))) (target := row_6.unit) (by decide +kernel) hx))

theorem flat7 (x : ℝ) (hx : 0 ≤ x) : node7 (x+7) = value x row_7.unit := by
  exact flat6 x hx

private theorem weights8 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-4,-4,-4] 2 z vs = value x (⟨[1],[12,3]⟩ : Fraction) * z + value x (⟨[-4,-1],[12,3]⟩ : Fraction) * vs 0 + value x (⟨[8,2],[12,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-4,-4,-4] + ∑ j : Fin 2, factor (x+7) [-4,-4,-4] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat8 (x : ℝ) (hx : 0 ≤ x) : node8 (x+7) = render x row_8 := by
  unfold node8
  rw [flat4 x hx, flat5 x hx, flat7 x hx, flat6 x hx]
  apply rowEq
  · simp only [rowRule,weights8 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[12,3]⟩) (.lit row_4.unit)) (.mul (.lit ⟨[-4,-1],[12,3]⟩) (.mul (.lit row_5.unit) (.lit row_7.unit)))) (.mul (.lit ⟨[8,2],[12,3]⟩) (.mul (.lit row_6.unit) (.lit row_5.unit))))) (target := row_8.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights8 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[12,3]⟩) (.lit row_4.three)) (.mul (.lit ⟨[-4,-1],[12,3]⟩) (.lit qZero))) (.mul (.lit ⟨[8,2],[12,3]⟩) (.lit qZero)))) (target := row_8.three) (by decide +kernel) hx))
  · simp only [rowRule,weights8 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[12,3]⟩) (.lit row_4.five)) (.mul (.lit ⟨[-4,-1],[12,3]⟩) (.lit qZero))) (.mul (.lit ⟨[8,2],[12,3]⟩) (.lit qZero)))) (target := row_8.five) (by decide +kernel) hx))

theorem flat9 (x : ℝ) (hx : 0 ≤ x) : node9 (x+7) = value x row_9.unit := by
  norm_num [node9,single,baseThree,baseFive,render,row_9,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> ring

private theorem weights10 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-4,-3] 0 z vs = value x (⟨[1],[9,2]⟩ : Fraction) * z + value x (⟨[5,1],[9,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-4,-3] + ∑ j : Fin 1, factor (x+7) [-4,-3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat10 (x : ℝ) (hx : 0 ≤ x) : node10 (x+7) = value x row_10.unit := by
  unfold node10
  rw [flat5 x hx, flat9 x hx]
  simp only [rowRule,weights10 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[9,2]⟩) (.lit qZero)) (.mul (.lit ⟨[5,1],[9,2]⟩) (.mul (.lit row_5.unit) (.lit row_9.unit))))) (target := row_10.unit) (by decide +kernel) hx))

private theorem weights11 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-4,-4,-3] 1 z vs = value x (⟨[-1],[13,3]⟩ : Fraction) * z + value x (⟨[4,1],[13,3]⟩ : Fraction) * vs 0 + value x (⟨[5,1],[13,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-4,-4,-3] + ∑ j : Fin 2, factor (x+7) [-4,-4,-3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat11 (x : ℝ) (hx : 0 ≤ x) : node11 (x+7) = render x row_11 := by
  unfold node11
  rw [flat8 x hx, flat5 x hx, flat10 x hx, flat6 x hx, flat9 x hx]
  apply rowEq
  · simp only [rowRule,weights11 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[13,3]⟩) (.lit row_8.unit)) (.mul (.lit ⟨[4,1],[13,3]⟩) (.mul (.lit row_5.unit) (.lit row_10.unit)))) (.mul (.lit ⟨[5,1],[13,3]⟩) (.mul (.lit row_6.unit) (.lit row_9.unit))))) (target := row_11.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights11 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[13,3]⟩) (.lit row_8.three)) (.mul (.lit ⟨[4,1],[13,3]⟩) (.lit qZero))) (.mul (.lit ⟨[5,1],[13,3]⟩) (.lit qZero)))) (target := row_11.three) (by decide +kernel) hx))
  · simp only [rowRule,weights11 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[13,3]⟩) (.lit row_8.five)) (.mul (.lit ⟨[4,1],[13,3]⟩) (.lit qZero))) (.mul (.lit ⟨[5,1],[13,3]⟩) (.lit qZero)))) (target := row_11.five) (by decide +kernel) hx))

private theorem weights12 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-3,-3] 1 z vs = value x (⟨[-1],[10,2]⟩ : Fraction) * z + value x (⟨[5,1],[10,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-3,-3] + ∑ j : Fin 1, factor (x+7) [-3,-3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat12 (x : ℝ) (hx : 0 ≤ x) : node12 (x+7) = value x row_12.unit := by
  unfold node12
  rw [flat9 x hx]
  simp only [rowRule,weights12 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[10,2]⟩) (.lit qZero)) (.mul (.lit ⟨[5,1],[10,2]⟩) (.mul (.lit row_9.unit) (.lit row_9.unit))))) (target := row_12.unit) (by decide +kernel) hx))

theorem flat13 (x : ℝ) (hx : 0 ≤ x) : node13 (x+7) = value x row_13.unit := by
  exact flat12 x hx

private theorem weights14 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-4,-3] 1 z vs = value x (⟨[-1],[9,2]⟩ : Fraction) * z + value x (⟨[4,1],[9,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-4,-3] + ∑ j : Fin 1, factor (x+7) [-4,-3] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat14 (x : ℝ) (hx : 0 ≤ x) : node14 (x+7) = value x row_14.unit := by
  unfold node14
  rw [flat5 x hx, flat9 x hx]
  simp only [rowRule,weights14 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[9,2]⟩) (.lit qZero)) (.mul (.lit ⟨[4,1],[9,2]⟩) (.mul (.lit row_5.unit) (.lit row_9.unit))))) (target := row_14.unit) (by decide +kernel) hx))

private theorem weights15 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-4,-3,-3] 0 z vs = value x (⟨[1],[14,3]⟩ : Fraction) * z + value x (⟨[10,2],[14,3]⟩ : Fraction) * vs 0 + value x (⟨[-5,-1],[14,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-4,-3,-3] + ∑ j : Fin 2, factor (x+7) [-4,-3,-3] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat15 (x : ℝ) (hx : 0 ≤ x) : node15 (x+7) = render x row_15 := by
  unfold node15
  rw [flat11 x hx, flat5 x hx, flat13 x hx, flat14 x hx, flat9 x hx]
  apply rowEq
  · simp only [rowRule,weights15 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[14,3]⟩) (.lit row_11.unit)) (.mul (.lit ⟨[10,2],[14,3]⟩) (.mul (.lit row_5.unit) (.lit row_13.unit)))) (.mul (.lit ⟨[-5,-1],[14,3]⟩) (.mul (.lit row_14.unit) (.lit row_9.unit))))) (target := row_15.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights15 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[14,3]⟩) (.lit row_11.three)) (.mul (.lit ⟨[10,2],[14,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-5,-1],[14,3]⟩) (.lit qZero)))) (target := row_15.three) (by decide +kernel) hx))
  · simp only [rowRule,weights15 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[14,3]⟩) (.lit row_11.five)) (.mul (.lit ⟨[10,2],[14,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-5,-1],[14,3]⟩) (.lit qZero)))) (target := row_15.five) (by decide +kernel) hx))

private theorem weights16 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-3,-3,-3] 2 z vs = value x (⟨[1],[15,3]⟩ : Fraction) * z + value x (⟨[-5,-1],[15,3]⟩ : Fraction) * vs 0 + value x (⟨[10,2],[15,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-3,-3,-3] + ∑ j : Fin 2, factor (x+7) [-3,-3,-3] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat16 (x : ℝ) (hx : 0 ≤ x) : node16 (x+7) = render x row_16 := by
  unfold node16
  rw [flat15 x hx, flat9 x hx, flat13 x hx, flat12 x hx]
  apply rowEq
  · simp only [rowRule,weights16 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[15,3]⟩) (.lit row_15.unit)) (.mul (.lit ⟨[-5,-1],[15,3]⟩) (.mul (.lit row_9.unit) (.lit row_13.unit)))) (.mul (.lit ⟨[10,2],[15,3]⟩) (.mul (.lit row_12.unit) (.lit row_9.unit))))) (target := row_16.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights16 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[15,3]⟩) (.lit row_15.three)) (.mul (.lit ⟨[-5,-1],[15,3]⟩) (.lit qZero))) (.mul (.lit ⟨[10,2],[15,3]⟩) (.lit qZero)))) (target := row_16.three) (by decide +kernel) hx))
  · simp only [rowRule,weights16 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[15,3]⟩) (.lit row_15.five)) (.mul (.lit ⟨[-5,-1],[15,3]⟩) (.lit qZero))) (.mul (.lit ⟨[10,2],[15,3]⟩) (.lit qZero)))) (target := row_16.five) (by decide +kernel) hx))

private theorem weights17 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-3,-2] 0 z vs = value x (⟨[1],[11,2]⟩ : Fraction) * z + value x (⟨[6,1],[11,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-3,-2] + ∑ j : Fin 1, factor (x+7) [-3,-2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat17 (x : ℝ) (hx : 0 ≤ x) : node17 (x+7) = value x row_17.unit := by
  unfold node17
  rw [flat9 x hx, flat1 x hx]
  simp only [rowRule,weights17 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[11,2]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[11,2]⟩) (.mul (.lit row_9.unit) (.lit row_1.unit))))) (target := row_17.unit) (by decide +kernel) hx))

private theorem weights18 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-3,-3,-2] 1 z vs = value x (⟨[-1],[16,3]⟩ : Fraction) * z + value x (⟨[5,1],[16,3]⟩ : Fraction) * vs 0 + value x (⟨[6,1],[16,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-3,-3,-2] + ∑ j : Fin 2, factor (x+7) [-3,-3,-2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat18 (x : ℝ) (hx : 0 ≤ x) : node18 (x+7) = render x row_18 := by
  unfold node18
  rw [flat16 x hx, flat9 x hx, flat17 x hx, flat12 x hx, flat1 x hx]
  apply rowEq
  · simp only [rowRule,weights18 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[16,3]⟩) (.lit row_16.unit)) (.mul (.lit ⟨[5,1],[16,3]⟩) (.mul (.lit row_9.unit) (.lit row_17.unit)))) (.mul (.lit ⟨[6,1],[16,3]⟩) (.mul (.lit row_12.unit) (.lit row_1.unit))))) (target := row_18.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights18 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[16,3]⟩) (.lit row_16.three)) (.mul (.lit ⟨[5,1],[16,3]⟩) (.lit qZero))) (.mul (.lit ⟨[6,1],[16,3]⟩) (.lit qZero)))) (target := row_18.three) (by decide +kernel) hx))
  · simp only [rowRule,weights18 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[16,3]⟩) (.lit row_16.five)) (.mul (.lit ⟨[5,1],[16,3]⟩) (.lit qZero))) (.mul (.lit ⟨[6,1],[16,3]⟩) (.lit qZero)))) (target := row_18.five) (by decide +kernel) hx))

private theorem weights19 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-2,-2] 1 z vs = value x (⟨[-1],[12,2]⟩ : Fraction) * z + value x (⟨[6,1],[12,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-2,-2] + ∑ j : Fin 1, factor (x+7) [-2,-2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat19 (x : ℝ) (hx : 0 ≤ x) : node19 (x+7) = value x row_19.unit := by
  unfold node19
  rw [flat1 x hx]
  simp only [rowRule,weights19 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[12,2]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[12,2]⟩) (.mul (.lit row_1.unit) (.lit row_1.unit))))) (target := row_19.unit) (by decide +kernel) hx))

theorem flat20 (x : ℝ) (hx : 0 ≤ x) : node20 (x+7) = value x row_20.unit := by
  exact flat19 x hx

private theorem weights21 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-3,-2] 1 z vs = value x (⟨[-1],[11,2]⟩ : Fraction) * z + value x (⟨[5,1],[11,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-3,-2] + ∑ j : Fin 1, factor (x+7) [-3,-2] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat21 (x : ℝ) (hx : 0 ≤ x) : node21 (x+7) = value x row_21.unit := by
  unfold node21
  rw [flat9 x hx, flat1 x hx]
  simp only [rowRule,weights21 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[11,2]⟩) (.lit qZero)) (.mul (.lit ⟨[5,1],[11,2]⟩) (.mul (.lit row_9.unit) (.lit row_1.unit))))) (target := row_21.unit) (by decide +kernel) hx))

private theorem weights22 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-3,-2,-2] 0 z vs = value x (⟨[1],[17,3]⟩ : Fraction) * z + value x (⟨[12,2],[17,3]⟩ : Fraction) * vs 0 + value x (⟨[-6,-1],[17,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-3,-2,-2] + ∑ j : Fin 2, factor (x+7) [-3,-2,-2] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat22 (x : ℝ) (hx : 0 ≤ x) : node22 (x+7) = render x row_22 := by
  unfold node22
  rw [flat18 x hx, flat9 x hx, flat20 x hx, flat21 x hx, flat1 x hx]
  apply rowEq
  · simp only [rowRule,weights22 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[17,3]⟩) (.lit row_18.unit)) (.mul (.lit ⟨[12,2],[17,3]⟩) (.mul (.lit row_9.unit) (.lit row_20.unit)))) (.mul (.lit ⟨[-6,-1],[17,3]⟩) (.mul (.lit row_21.unit) (.lit row_1.unit))))) (target := row_22.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights22 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[17,3]⟩) (.lit row_18.three)) (.mul (.lit ⟨[12,2],[17,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-6,-1],[17,3]⟩) (.lit qZero)))) (target := row_22.three) (by decide +kernel) hx))
  · simp only [rowRule,weights22 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[17,3]⟩) (.lit row_18.five)) (.mul (.lit ⟨[12,2],[17,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-6,-1],[17,3]⟩) (.lit qZero)))) (target := row_22.five) (by decide +kernel) hx))

private theorem weights23 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-2,-2,-2] 2 z vs = value x (⟨[1],[18,3]⟩ : Fraction) * z + value x (⟨[-6,-1],[18,3]⟩ : Fraction) * vs 0 + value x (⟨[12,2],[18,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-2,-2,-2] + ∑ j : Fin 2, factor (x+7) [-2,-2,-2] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat23 (x : ℝ) (hx : 0 ≤ x) : node23 (x+7) = render x row_23 := by
  unfold node23
  rw [flat22 x hx, flat1 x hx, flat20 x hx, flat19 x hx]
  apply rowEq
  · simp only [rowRule,weights23 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[18,3]⟩) (.lit row_22.unit)) (.mul (.lit ⟨[-6,-1],[18,3]⟩) (.mul (.lit row_1.unit) (.lit row_20.unit)))) (.mul (.lit ⟨[12,2],[18,3]⟩) (.mul (.lit row_19.unit) (.lit row_1.unit))))) (target := row_23.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights23 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[18,3]⟩) (.lit row_22.three)) (.mul (.lit ⟨[-6,-1],[18,3]⟩) (.lit qZero))) (.mul (.lit ⟨[12,2],[18,3]⟩) (.lit qZero)))) (target := row_23.three) (by decide +kernel) hx))
  · simp only [rowRule,weights23 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[18,3]⟩) (.lit row_22.five)) (.mul (.lit ⟨[-6,-1],[18,3]⟩) (.lit qZero))) (.mul (.lit ⟨[12,2],[18,3]⟩) (.lit qZero)))) (target := row_23.five) (by decide +kernel) hx))

private theorem weights24 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-2,-2,-1] 1 z vs = value x (⟨[-1],[19,3]⟩ : Fraction) * z + value x (⟨[6,1],[19,3]⟩ : Fraction) * vs 0 + value x (⟨[7,1],[19,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-2,-2,-1] + ∑ j : Fin 2, factor (x+7) [-2,-2,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat24 (x : ℝ) (hx : 0 ≤ x) : node24 (x+7) = render x row_24 := by
  unfold node24
  rw [flat23 x hx, flat1 x hx, flat2 x hx, flat19 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights24 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[19,3]⟩) (.lit row_23.unit)) (.mul (.lit ⟨[6,1],[19,3]⟩) (.mul (.lit row_1.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[7,1],[19,3]⟩) (.mul (.lit row_19.unit) (.lit row_0.unit))))) (target := row_24.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights24 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[19,3]⟩) (.lit row_23.three)) (.mul (.lit ⟨[6,1],[19,3]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[19,3]⟩) (.lit qZero)))) (target := row_24.three) (by decide +kernel) hx))
  · simp only [rowRule,weights24 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[19,3]⟩) (.lit row_23.five)) (.mul (.lit ⟨[6,1],[19,3]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[19,3]⟩) (.lit qZero)))) (target := row_24.five) (by decide +kernel) hx))

theorem flat25 (x : ℝ) (hx : 0 ≤ x) : node25 (x+7) = value x row_25.unit := by
  exact flat3 x hx

private theorem weights26 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-2,-1] 1 z vs = value x (⟨[-1],[13,2]⟩ : Fraction) * z + value x (⟨[6,1],[13,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-2,-1] + ∑ j : Fin 1, factor (x+7) [-2,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat26 (x : ℝ) (hx : 0 ≤ x) : node26 (x+7) = value x row_26.unit := by
  unfold node26
  rw [flat1 x hx, flat0 x hx]
  simp only [rowRule,weights26 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[13,2]⟩) (.lit qZero)) (.mul (.lit ⟨[6,1],[13,2]⟩) (.mul (.lit row_1.unit) (.lit row_0.unit))))) (target := row_26.unit) (by decide +kernel) hx))

private theorem weights27 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-2,-1,-1] 0 z vs = value x (⟨[1],[20,3]⟩ : Fraction) * z + value x (⟨[14,2],[20,3]⟩ : Fraction) * vs 0 + value x (⟨[-7,-1],[20,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-1,-1] + ∑ j : Fin 2, factor (x+7) [-2,-1,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat27 (x : ℝ) (hx : 0 ≤ x) : node27 (x+7) = render x row_27 := by
  unfold node27
  rw [flat24 x hx, flat1 x hx, flat25 x hx, flat26 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights27 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_24.unit)) (.mul (.lit ⟨[14,2],[20,3]⟩) (.mul (.lit row_1.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[-7,-1],[20,3]⟩) (.mul (.lit row_26.unit) (.lit row_0.unit))))) (target := row_27.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights27 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_24.three)) (.mul (.lit ⟨[14,2],[20,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-7,-1],[20,3]⟩) (.lit qZero)))) (target := row_27.three) (by decide +kernel) hx))
  · simp only [rowRule,weights27 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_24.five)) (.mul (.lit ⟨[14,2],[20,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-7,-1],[20,3]⟩) (.lit qZero)))) (target := row_27.five) (by decide +kernel) hx))

private theorem weights28 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-1,-1] 2 z vs = value x (⟨[1],[21,3]⟩ : Fraction) * z + value x (⟨[-7,-1],[21,3]⟩ : Fraction) * vs 0 + value x (⟨[14,2],[21,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-1,-1] + ∑ j : Fin 2, factor (x+7) [-1,-1,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat28 (x : ℝ) (hx : 0 ≤ x) : node28 (x+7) = render x row_28 := by
  unfold node28
  rw [flat27 x hx, flat0 x hx, flat25 x hx, flat3 x hx]
  apply rowEq
  · simp only [rowRule,weights28 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_27.unit)) (.mul (.lit ⟨[-7,-1],[21,3]⟩) (.mul (.lit row_0.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[14,2],[21,3]⟩) (.mul (.lit row_3.unit) (.lit row_0.unit))))) (target := row_28.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights28 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_27.three)) (.mul (.lit ⟨[-7,-1],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[14,2],[21,3]⟩) (.lit qZero)))) (target := row_28.three) (by decide +kernel) hx))
  · simp only [rowRule,weights28 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_27.five)) (.mul (.lit ⟨[-7,-1],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[14,2],[21,3]⟩) (.lit qZero)))) (target := row_28.five) (by decide +kernel) hx))

private theorem weights29 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-1,-1] 1 z vs = value x (⟨[-1],[21,3]⟩ : Fraction) * z + value x (⟨[7,1],[21,3]⟩ : Fraction) * vs 0 + value x (⟨[7,1],[21,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,-1] + ∑ j : Fin 2, factor (x+7) [-1,-1,-1] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat29 (x : ℝ) (hx : 0 ≤ x) : node29 (x+7) = render x row_29 := by
  unfold node29
  rw [flat27 x hx, flat0 x hx, flat25 x hx, flat3 x hx]
  apply rowEq
  · simp only [rowRule,weights29 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[21,3]⟩) (.lit row_27.unit)) (.mul (.lit ⟨[7,1],[21,3]⟩) (.mul (.lit row_0.unit) (.lit row_25.unit)))) (.mul (.lit ⟨[7,1],[21,3]⟩) (.mul (.lit row_3.unit) (.lit row_0.unit))))) (target := row_29.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights29 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[21,3]⟩) (.lit row_27.three)) (.mul (.lit ⟨[7,1],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[21,3]⟩) (.lit qZero)))) (target := row_29.three) (by decide +kernel) hx))
  · simp only [rowRule,weights29 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[21,3]⟩) (.lit row_27.five)) (.mul (.lit ⟨[7,1],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[7,1],[21,3]⟩) (.lit qZero)))) (target := row_29.five) (by decide +kernel) hx))

private theorem weights30 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-2,-2,-1] 0 z vs = value x (⟨[1],[19,3]⟩ : Fraction) * z + value x (⟨[13,2],[19,3]⟩ : Fraction) * vs 0 + value x (⟨[-7,-1],[19,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-2,-2,-1] + ∑ j : Fin 2, factor (x+7) [-2,-2,-1] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat30 (x : ℝ) (hx : 0 ≤ x) : node30 (x+7) = render x row_30 := by
  unfold node30
  rw [flat23 x hx, flat1 x hx, flat2 x hx, flat19 x hx, flat0 x hx]
  apply rowEq
  · simp only [rowRule,weights30 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[19,3]⟩) (.lit row_23.unit)) (.mul (.lit ⟨[13,2],[19,3]⟩) (.mul (.lit row_1.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[-7,-1],[19,3]⟩) (.mul (.lit row_19.unit) (.lit row_0.unit))))) (target := row_30.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights30 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[19,3]⟩) (.lit row_23.three)) (.mul (.lit ⟨[13,2],[19,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-7,-1],[19,3]⟩) (.lit qZero)))) (target := row_30.three) (by decide +kernel) hx))
  · simp only [rowRule,weights30 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[19,3]⟩) (.lit row_23.five)) (.mul (.lit ⟨[13,2],[19,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-7,-1],[19,3]⟩) (.lit qZero)))) (target := row_30.five) (by decide +kernel) hx))

private theorem weights31 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-2,-1] 2 z vs = value x (⟨[1],[20,3]⟩ : Fraction) * z + value x (⟨[-7,-1],[20,3]⟩ : Fraction) * vs 0 + value x (⟨[13,2],[20,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^2 * (z / total (x+7) [-1,-2,-1] + ∑ j : Fin 2, factor (x+7) [-1,-2,-1] 2 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat31 (x : ℝ) (hx : 0 ≤ x) : node31 (x+7) = render x row_31 := by
  unfold node31
  rw [flat30 x hx, flat0 x hx, flat2 x hx]
  apply rowEq
  · simp only [rowRule,weights31 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_30.unit)) (.mul (.lit ⟨[-7,-1],[20,3]⟩) (.mul (.lit row_0.unit) (.lit row_2.unit)))) (.mul (.lit ⟨[13,2],[20,3]⟩) (.mul (.lit row_2.unit) (.lit row_0.unit))))) (target := row_31.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights31 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_30.three)) (.mul (.lit ⟨[-7,-1],[20,3]⟩) (.lit qZero))) (.mul (.lit ⟨[13,2],[20,3]⟩) (.lit qZero)))) (target := row_31.three) (by decide +kernel) hx))
  · simp only [rowRule,weights31 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[20,3]⟩) (.lit row_30.five)) (.mul (.lit ⟨[-7,-1],[20,3]⟩) (.lit qZero))) (.mul (.lit ⟨[13,2],[20,3]⟩) (.lit qZero)))) (target := row_31.five) (by decide +kernel) hx))

theorem flat32 (x : ℝ) (hx : 0 ≤ x) : node32 (x+7) = value x row_32.unit := by
  norm_num [node32,single,baseThree,baseFive,render,row_32,value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> ring

private theorem weights33 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-2,0] 0 z vs = value x (⟨[1],[21,3]⟩ : Fraction) * z + value x (⟨[14,2],[21,3]⟩ : Fraction) * vs 0 + value x (⟨[-8,-1],[21,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,-2,0] + ∑ j : Fin 2, factor (x+7) [-1,-2,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat33 (x : ℝ) (hx : 0 ≤ x) : node33 (x+7) = render x row_33 := by
  unfold node33
  rw [flat31 x hx, flat0 x hx, flat3 x hx, flat2 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights33 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_31.unit)) (.mul (.lit ⟨[14,2],[21,3]⟩) (.mul (.lit row_0.unit) (.lit row_3.unit)))) (.mul (.lit ⟨[-8,-1],[21,3]⟩) (.mul (.lit row_2.unit) (.lit row_32.unit))))) (target := row_33.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights33 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_31.three)) (.mul (.lit ⟨[14,2],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[21,3]⟩) (.lit qZero)))) (target := row_33.three) (by decide +kernel) hx))
  · simp only [rowRule,weights33 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[21,3]⟩) (.lit row_31.five)) (.mul (.lit ⟨[14,2],[21,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[21,3]⟩) (.lit qZero)))) (target := row_33.five) (by decide +kernel) hx))

private theorem weights34 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-1,0] 0 z vs = value x (⟨[1],[15,2]⟩ : Fraction) * z + value x (⟨[8,1],[15,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,0] + ∑ j : Fin 1, factor (x+7) [-1,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat34 (x : ℝ) (hx : 0 ≤ x) : node34 (x+7) = value x row_34.unit := by
  unfold node34
  rw [flat0 x hx, flat32 x hx]
  simp only [rowRule,weights34 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[1],[15,2]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[15,2]⟩) (.mul (.lit row_0.unit) (.lit row_32.unit))))) (target := row_34.unit) (by decide +kernel) hx))

private theorem weights35 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [0,0] 1 z vs = value x (⟨[-1],[16,2]⟩ : Fraction) * z + value x (⟨[8,1],[16,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [0,0] + ∑ j : Fin 1, factor (x+7) [0,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat35 (x : ℝ) (hx : 0 ≤ x) : node35 (x+7) = value x row_35.unit := by
  unfold node35
  rw [flat32 x hx]
  simp only [rowRule,weights35 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[16,2]⟩) (.lit qZero)) (.mul (.lit ⟨[8,1],[16,2]⟩) (.mul (.lit row_32.unit) (.lit row_32.unit))))) (target := row_35.unit) (by decide +kernel) hx))

private theorem weights36 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,-1,0] 1 z vs = value x (⟨[-1],[22,3]⟩ : Fraction) * z + value x (⟨[7,1],[22,3]⟩ : Fraction) * vs 0 + value x (⟨[8,1],[22,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,-1,0] + ∑ j : Fin 2, factor (x+7) [-1,-1,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat36 (x : ℝ) (hx : 0 ≤ x) : node36 (x+7) = render x row_36 := by
  unfold node36
  rw [flat28 x hx, flat0 x hx, flat34 x hx, flat3 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights36 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[22,3]⟩) (.lit row_28.unit)) (.mul (.lit ⟨[7,1],[22,3]⟩) (.mul (.lit row_0.unit) (.lit row_34.unit)))) (.mul (.lit ⟨[8,1],[22,3]⟩) (.mul (.lit row_3.unit) (.lit row_32.unit))))) (target := row_36.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights36 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[22,3]⟩) (.lit row_28.three)) (.mul (.lit ⟨[7,1],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[22,3]⟩) (.lit qZero)))) (target := row_36.three) (by decide +kernel) hx))
  · simp only [rowRule,weights36 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[-1],[22,3]⟩) (.lit row_28.five)) (.mul (.lit ⟨[7,1],[22,3]⟩) (.lit qZero))) (.mul (.lit ⟨[8,1],[22,3]⟩) (.lit qZero)))) (target := row_36.five) (by decide +kernel) hx))

theorem flat37 (x : ℝ) (hx : 0 ≤ x) : node37 (x+7) = value x row_37.unit := by
  exact flat35 x hx

private theorem weights38 (x z : ℝ) (hx : 0≤x) (vs : Fin 1 → ℝ) :
    rule (x+7) [-1,0] 1 z vs = value x (⟨[-1],[15,2]⟩ : Fraction) * z + value x (⟨[7,1],[15,2]⟩ : Fraction) * vs 0 := by
  change (-1:ℝ)^1 * (z / total (x+7) [-1,0] + ∑ j : Fin 1, factor (x+7) [-1,0] 1 j.val * vs j) = _
  rw [Fin.sum_univ_one]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat38 (x : ℝ) (hx : 0 ≤ x) : node38 (x+7) = value x row_38.unit := by
  unfold node38
  rw [flat0 x hx, flat32 x hx]
  simp only [rowRule,weights38 x _ hx,render,embed,scale,Matrix.cons_val]
  exact (by simpa only [interp,valueZero] using (checked (e := (.add (.mul (.lit ⟨[-1],[15,2]⟩) (.lit qZero)) (.mul (.lit ⟨[7,1],[15,2]⟩) (.mul (.lit row_0.unit) (.lit row_32.unit))))) (target := row_38.unit) (by decide +kernel) hx))

private theorem weights39 (x z : ℝ) (hx : 0≤x) (vs : Fin 2 → ℝ) :
    rule (x+7) [-1,0,0] 0 z vs = value x (⟨[1],[23,3]⟩ : Fraction) * z + value x (⟨[16,2],[23,3]⟩ : Fraction) * vs 0 + value x (⟨[-8,-1],[23,3]⟩ : Fraction) * vs 1 := by
  change (-1:ℝ)^0 * (z / total (x+7) [-1,0,0] + ∑ j : Fin 2, factor (x+7) [-1,0,0] 0 j.val * vs j) = _
  rw [Fin.sum_univ_two]
  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]
  ring_nf <;> field_simp (disch := positivity) <;> ring

theorem flat39 (x : ℝ) (hx : 0 ≤ x) : node39 (x+7) = render x row_39 := by
  unfold node39
  rw [flat36 x hx, flat0 x hx, flat37 x hx, flat38 x hx, flat32 x hx]
  apply rowEq
  · simp only [rowRule,weights39 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_36.unit)) (.mul (.lit ⟨[16,2],[23,3]⟩) (.mul (.lit row_0.unit) (.lit row_37.unit)))) (.mul (.lit ⟨[-8,-1],[23,3]⟩) (.mul (.lit row_38.unit) (.lit row_32.unit))))) (target := row_39.unit) (by decide +kernel) hx))
  · simp only [rowRule,weights39 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_36.three)) (.mul (.lit ⟨[16,2],[23,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[23,3]⟩) (.lit qZero)))) (target := row_39.three) (by decide +kernel) hx))
  · simp only [rowRule,weights39 x _ hx,render,embed,scale,Matrix.cons_val]
    exact (by simpa only [interp,valueZero] using (checked (e := (.add (.add (.mul (.lit ⟨[1],[23,3]⟩) (.lit row_36.five)) (.mul (.lit ⟨[16,2],[23,3]⟩) (.lit qZero))) (.mul (.lit ⟨[-8,-1],[23,3]⟩) (.lit qZero)))) (target := row_39.five) (by decide +kernel) hx))

end A181199.CertifiedPathOracle
