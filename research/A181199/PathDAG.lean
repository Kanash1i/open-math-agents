import PathExpression

/-! Generated, finite path-expression certificate for the signed component expansion
in minimumnz's A181199 proof. Coefficients are arithmetic expressions in the
reference width. Each triple carries the coordinates of 1, B₃ and B₅.
See generate_path_dag.py for the dependency construction. -/
namespace A181199.PathExpression.DAG
open A181199.PathExpression
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private abbrev threeBase : Shift := [-4,-4,-4]
private abbrev fiveBase : Shift := [-2,-2,-2,-2,-2]

noncomputable def node0 (x : ℝ) : ℝ := single x (0)
private theorem sound0 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0] = (node0 n) := by
  exact H.one (0) (by omega)

noncomputable def node1 (x : ℝ) : ℝ := single x (-1)
private theorem sound1 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1] = (node1 n) := by
  exact H.one (-1) (by omega)

noncomputable def node2 (x : ℝ) : ℝ := rule x [-2,-1] 0 0 ![(node1 x) * (node0 x)]
private theorem sound2 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1] = (node2 n) := by
  calc
    P [-1,-1] = _ := (congrArg P (by decide : [-1,-1] = bump [-2,-1] 0)).trans (H.raise [-2,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node2]
      apply congrArg₂ (rule (n:ℝ) [-2,-1] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-2,-1] 0) * P (right [-2,-1] 0) = (node1 n) * (node0 n)
          rw [show left [-2,-1] 0=[-1] by decide,show right [-2,-1] 0=[0] by decide]
          rw [sound1 hn H, sound0 hn H]

noncomputable def node3 (x : ℝ) : ℝ := rule x [-1,-1] 1 0 ![(node0 x) * (node0 x)]
private theorem sound3 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0] = (node3 n) := by
  calc
    P [-1,0] = _ := (congrArg P (by decide : [-1,0] = bump [-1,-1] 1)).trans (H.raise [-1,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node3]
      apply congrArg₂ (rule (n:ℝ) [-1,-1] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-1,-1] 0) * P (right [-1,-1] 0) = (node0 n) * (node0 n)
          rw [show left [-1,-1] 0=[0] by decide,show right [-1,-1] 0=[0] by decide]
          rw [sound0 hn H]

noncomputable def node4 (_x : ℝ) : Row := baseThree
private theorem sound4 {n : ℕ} {P : Shift → ℝ} (_hn : 7≤n) (_H : Laws n P) : P [-4,-4,-4] = (eval (P threeBase) (P fiveBase) (node4 n)) := by
  symm; exact eval_three _ _

noncomputable def node5 (x : ℝ) : ℝ := single x (-3)
private theorem sound5 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3] = (node5 n) := by
  exact H.one (-3) (by omega)

noncomputable def node6 (x : ℝ) : ℝ := rule x [-4,-4] 1 0 ![(node5 x) * (node5 x)]
private theorem sound6 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-4,-3] = (node6 n) := by
  calc
    P [-4,-3] = _ := (congrArg P (by decide : [-4,-3] = bump [-4,-4] 1)).trans (H.raise [-4,-4] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node6]
      apply congrArg₂ (rule (n:ℝ) [-4,-4] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-4,-4] 0) * P (right [-4,-4] 0) = (node5 n) * (node5 n)
          rw [show left [-4,-4] 0=[-3] by decide,show right [-4,-4] 0=[-3] by decide]
          rw [sound5 hn H]

noncomputable def node7 (x : ℝ) : ℝ := (node6 x)
private theorem sound7 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-4] = (node7 n) := by
  exact (H.reverse [-3,-4] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound6 hn H)

noncomputable def node8 (x : ℝ) : Row := rowRule x [-4,-4,-4] 2 (node4 x) ![(embed ((node5 x) * (node7 x))), (embed ((node6 x) * (node5 x)))]
private theorem sound8 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-4,-4,-3] = (eval (P threeBase) (P fiveBase) (node8 n)) := by
  calc
    P [-4,-4,-3] = _ := (congrArg P (by decide : [-4,-4,-3] = bump [-4,-4,-4] 2)).trans (H.raise [-4,-4,-4] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node8, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-4,-4,-4] 2)
      · exact (sound4 hn H)
      · funext j
        fin_cases j
        · change P (left [-4,-4,-4] 0) * P (right [-4,-4,-4] 0) = eval (P threeBase) (P fiveBase) (embed ((node5 n) * (node7 n)))
          rw [show left [-4,-4,-4] 0=[-3] by decide,show right [-4,-4,-4] 0=[-3,-4] by decide]
          rw [sound5 hn H, sound7 hn H, eval_embed]
        · change P (left [-4,-4,-4] 1) * P (right [-4,-4,-4] 1) = eval (P threeBase) (P fiveBase) (embed ((node6 n) * (node5 n)))
          rw [show left [-4,-4,-4] 1=[-4,-3] by decide,show right [-4,-4,-4] 1=[-3] by decide]
          rw [sound6 hn H, sound5 hn H, eval_embed]

noncomputable def node9 (x : ℝ) : ℝ := single x (-2)
private theorem sound9 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2] = (node9 n) := by
  exact H.one (-2) (by omega)

noncomputable def node10 (x : ℝ) : ℝ := rule x [-4,-3] 0 0 ![(node5 x) * (node9 x)]
private theorem sound10 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-3] = (node10 n) := by
  calc
    P [-3,-3] = _ := (congrArg P (by decide : [-3,-3] = bump [-4,-3] 0)).trans (H.raise [-4,-3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node10]
      apply congrArg₂ (rule (n:ℝ) [-4,-3] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-4,-3] 0) * P (right [-4,-3] 0) = (node5 n) * (node9 n)
          rw [show left [-4,-3] 0=[-3] by decide,show right [-4,-3] 0=[-2] by decide]
          rw [sound5 hn H, sound9 hn H]

noncomputable def node11 (x : ℝ) : Row := rowRule x [-4,-4,-3] 1 (node8 x) ![(embed ((node5 x) * (node10 x))), (embed ((node6 x) * (node9 x)))]
private theorem sound11 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-4,-3,-3] = (eval (P threeBase) (P fiveBase) (node11 n)) := by
  calc
    P [-4,-3,-3] = _ := (congrArg P (by decide : [-4,-3,-3] = bump [-4,-4,-3] 1)).trans (H.raise [-4,-4,-3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node11, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-4,-4,-3] 1)
      · exact (sound8 hn H)
      · funext j
        fin_cases j
        · change P (left [-4,-4,-3] 0) * P (right [-4,-4,-3] 0) = eval (P threeBase) (P fiveBase) (embed ((node5 n) * (node10 n)))
          rw [show left [-4,-4,-3] 0=[-3] by decide,show right [-4,-4,-3] 0=[-3,-3] by decide]
          rw [sound5 hn H, sound10 hn H, eval_embed]
        · change P (left [-4,-4,-3] 1) * P (right [-4,-4,-3] 1) = eval (P threeBase) (P fiveBase) (embed ((node6 n) * (node9 n)))
          rw [show left [-4,-4,-3] 1=[-4,-3] by decide,show right [-4,-4,-3] 1=[-2] by decide]
          rw [sound6 hn H, sound9 hn H, eval_embed]

noncomputable def node12 (x : ℝ) : ℝ := rule x [-3,-3] 1 0 ![(node9 x) * (node9 x)]
private theorem sound12 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-2] = (node12 n) := by
  calc
    P [-3,-2] = _ := (congrArg P (by decide : [-3,-2] = bump [-3,-3] 1)).trans (H.raise [-3,-3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node12]
      apply congrArg₂ (rule (n:ℝ) [-3,-3] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-3,-3] 0) * P (right [-3,-3] 0) = (node9 n) * (node9 n)
          rw [show left [-3,-3] 0=[-2] by decide,show right [-3,-3] 0=[-2] by decide]
          rw [sound9 hn H]

noncomputable def node13 (x : ℝ) : ℝ := (node12 x)
private theorem sound13 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-3] = (node13 n) := by
  exact (H.reverse [-2,-3] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound12 hn H)

noncomputable def node14 (x : ℝ) : ℝ := rule x [-4,-3] 1 0 ![(node5 x) * (node9 x)]
private theorem sound14 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-4,-2] = (node14 n) := by
  calc
    P [-4,-2] = _ := (congrArg P (by decide : [-4,-2] = bump [-4,-3] 1)).trans (H.raise [-4,-3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node14]
      apply congrArg₂ (rule (n:ℝ) [-4,-3] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-4,-3] 0) * P (right [-4,-3] 0) = (node5 n) * (node9 n)
          rw [show left [-4,-3] 0=[-3] by decide,show right [-4,-3] 0=[-2] by decide]
          rw [sound5 hn H, sound9 hn H]

noncomputable def node15 (x : ℝ) : Row := rowRule x [-4,-3,-3] 0 (node11 x) ![(embed ((node5 x) * (node13 x))), (embed ((node14 x) * (node9 x)))]
private theorem sound15 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-3,-3] = (eval (P threeBase) (P fiveBase) (node15 n)) := by
  calc
    P [-3,-3,-3] = _ := (congrArg P (by decide : [-3,-3,-3] = bump [-4,-3,-3] 0)).trans (H.raise [-4,-3,-3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node15, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-4,-3,-3] 0)
      · exact (sound11 hn H)
      · funext j
        fin_cases j
        · change P (left [-4,-3,-3] 0) * P (right [-4,-3,-3] 0) = eval (P threeBase) (P fiveBase) (embed ((node5 n) * (node13 n)))
          rw [show left [-4,-3,-3] 0=[-3] by decide,show right [-4,-3,-3] 0=[-2,-3] by decide]
          rw [sound5 hn H, sound13 hn H, eval_embed]
        · change P (left [-4,-3,-3] 1) * P (right [-4,-3,-3] 1) = eval (P threeBase) (P fiveBase) (embed ((node14 n) * (node9 n)))
          rw [show left [-4,-3,-3] 1=[-4,-2] by decide,show right [-4,-3,-3] 1=[-2] by decide]
          rw [sound14 hn H, sound9 hn H, eval_embed]

noncomputable def node16 (x : ℝ) : Row := rowRule x [-3,-3,-3] 2 (node15 x) ![(embed ((node9 x) * (node13 x))), (embed ((node12 x) * (node9 x)))]
private theorem sound16 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-3,-2] = (eval (P threeBase) (P fiveBase) (node16 n)) := by
  calc
    P [-3,-3,-2] = _ := (congrArg P (by decide : [-3,-3,-2] = bump [-3,-3,-3] 2)).trans (H.raise [-3,-3,-3] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node16, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-3,-3,-3] 2)
      · exact (sound15 hn H)
      · funext j
        fin_cases j
        · change P (left [-3,-3,-3] 0) * P (right [-3,-3,-3] 0) = eval (P threeBase) (P fiveBase) (embed ((node9 n) * (node13 n)))
          rw [show left [-3,-3,-3] 0=[-2] by decide,show right [-3,-3,-3] 0=[-2,-3] by decide]
          rw [sound9 hn H, sound13 hn H, eval_embed]
        · change P (left [-3,-3,-3] 1) * P (right [-3,-3,-3] 1) = eval (P threeBase) (P fiveBase) (embed ((node12 n) * (node9 n)))
          rw [show left [-3,-3,-3] 1=[-3,-2] by decide,show right [-3,-3,-3] 1=[-2] by decide]
          rw [sound12 hn H, sound9 hn H, eval_embed]

noncomputable def node17 (x : ℝ) : ℝ := rule x [-3,-2] 0 0 ![(node9 x) * (node1 x)]
private theorem sound17 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2] = (node17 n) := by
  calc
    P [-2,-2] = _ := (congrArg P (by decide : [-2,-2] = bump [-3,-2] 0)).trans (H.raise [-3,-2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node17]
      apply congrArg₂ (rule (n:ℝ) [-3,-2] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-3,-2] 0) * P (right [-3,-2] 0) = (node9 n) * (node1 n)
          rw [show left [-3,-2] 0=[-2] by decide,show right [-3,-2] 0=[-1] by decide]
          rw [sound9 hn H, sound1 hn H]

noncomputable def node18 (x : ℝ) : Row := rowRule x [-3,-3,-2] 1 (node16 x) ![(embed ((node9 x) * (node17 x))), (embed ((node12 x) * (node1 x)))]
private theorem sound18 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-2,-2] = (eval (P threeBase) (P fiveBase) (node18 n)) := by
  calc
    P [-3,-2,-2] = _ := (congrArg P (by decide : [-3,-2,-2] = bump [-3,-3,-2] 1)).trans (H.raise [-3,-3,-2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node18, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-3,-3,-2] 1)
      · exact (sound16 hn H)
      · funext j
        fin_cases j
        · change P (left [-3,-3,-2] 0) * P (right [-3,-3,-2] 0) = eval (P threeBase) (P fiveBase) (embed ((node9 n) * (node17 n)))
          rw [show left [-3,-3,-2] 0=[-2] by decide,show right [-3,-3,-2] 0=[-2,-2] by decide]
          rw [sound9 hn H, sound17 hn H, eval_embed]
        · change P (left [-3,-3,-2] 1) * P (right [-3,-3,-2] 1) = eval (P threeBase) (P fiveBase) (embed ((node12 n) * (node1 n)))
          rw [show left [-3,-3,-2] 1=[-3,-2] by decide,show right [-3,-3,-2] 1=[-1] by decide]
          rw [sound12 hn H, sound1 hn H, eval_embed]

noncomputable def node19 (x : ℝ) : ℝ := rule x [-2,-2] 1 0 ![(node1 x) * (node1 x)]
private theorem sound19 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1] = (node19 n) := by
  calc
    P [-2,-1] = _ := (congrArg P (by decide : [-2,-1] = bump [-2,-2] 1)).trans (H.raise [-2,-2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node19]
      apply congrArg₂ (rule (n:ℝ) [-2,-2] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-2,-2] 0) * P (right [-2,-2] 0) = (node1 n) * (node1 n)
          rw [show left [-2,-2] 0=[-1] by decide,show right [-2,-2] 0=[-1] by decide]
          rw [sound1 hn H]

noncomputable def node20 (x : ℝ) : ℝ := (node19 x)
private theorem sound20 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2] = (node20 n) := by
  exact (H.reverse [-1,-2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound19 hn H)

noncomputable def node21 (x : ℝ) : ℝ := rule x [-3,-2] 1 0 ![(node9 x) * (node1 x)]
private theorem sound21 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-3,-1] = (node21 n) := by
  calc
    P [-3,-1] = _ := (congrArg P (by decide : [-3,-1] = bump [-3,-2] 1)).trans (H.raise [-3,-2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node21]
      apply congrArg₂ (rule (n:ℝ) [-3,-2] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-3,-2] 0) * P (right [-3,-2] 0) = (node9 n) * (node1 n)
          rw [show left [-3,-2] 0=[-2] by decide,show right [-3,-2] 0=[-1] by decide]
          rw [sound9 hn H, sound1 hn H]

noncomputable def node22 (x : ℝ) : Row := rowRule x [-3,-2,-2] 0 (node18 x) ![(embed ((node9 x) * (node20 x))), (embed ((node21 x) * (node1 x)))]
private theorem sound22 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-2] = (eval (P threeBase) (P fiveBase) (node22 n)) := by
  calc
    P [-2,-2,-2] = _ := (congrArg P (by decide : [-2,-2,-2] = bump [-3,-2,-2] 0)).trans (H.raise [-3,-2,-2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node22, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-3,-2,-2] 0)
      · exact (sound18 hn H)
      · funext j
        fin_cases j
        · change P (left [-3,-2,-2] 0) * P (right [-3,-2,-2] 0) = eval (P threeBase) (P fiveBase) (embed ((node9 n) * (node20 n)))
          rw [show left [-3,-2,-2] 0=[-2] by decide,show right [-3,-2,-2] 0=[-1,-2] by decide]
          rw [sound9 hn H, sound20 hn H, eval_embed]
        · change P (left [-3,-2,-2] 1) * P (right [-3,-2,-2] 1) = eval (P threeBase) (P fiveBase) (embed ((node21 n) * (node1 n)))
          rw [show left [-3,-2,-2] 1=[-3,-1] by decide,show right [-3,-2,-2] 1=[-1] by decide]
          rw [sound21 hn H, sound1 hn H, eval_embed]

noncomputable def node23 (x : ℝ) : Row := rowRule x [-2,-2,-2] 2 (node22 x) ![(embed ((node1 x) * (node20 x))), (embed ((node19 x) * (node1 x)))]
private theorem sound23 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-1] = (eval (P threeBase) (P fiveBase) (node23 n)) := by
  calc
    P [-2,-2,-1] = _ := (congrArg P (by decide : [-2,-2,-1] = bump [-2,-2,-2] 2)).trans (H.raise [-2,-2,-2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node23, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2] 2)
      · exact (sound22 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2] 0) * P (right [-2,-2,-2] 0) = eval (P threeBase) (P fiveBase) (embed ((node1 n) * (node20 n)))
          rw [show left [-2,-2,-2] 0=[-1] by decide,show right [-2,-2,-2] 0=[-1,-2] by decide]
          rw [sound1 hn H, sound20 hn H, eval_embed]
        · change P (left [-2,-2,-2] 1) * P (right [-2,-2,-2] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node1 n)))
          rw [show left [-2,-2,-2] 1=[-2,-1] by decide,show right [-2,-2,-2] 1=[-1] by decide]
          rw [sound19 hn H, sound1 hn H, eval_embed]

noncomputable def node24 (x : ℝ) : Row := rowRule x [-2,-2,-1] 1 (node23 x) ![(embed ((node1 x) * (node2 x))), (embed ((node19 x) * (node0 x)))]
private theorem sound24 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node24 n)) := by
  calc
    P [-2,-1,-1] = _ := (congrArg P (by decide : [-2,-1,-1] = bump [-2,-2,-1] 1)).trans (H.raise [-2,-2,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node24, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1] 1)
      · exact (sound23 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1] 0) * P (right [-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node1 n) * (node2 n)))
          rw [show left [-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-1] 0=[-1,-1] by decide]
          rw [sound1 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-2,-1] 1) * P (right [-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node0 n)))
          rw [show left [-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-1] 1=[0] by decide]
          rw [sound19 hn H, sound0 hn H, eval_embed]

noncomputable def node25 (x : ℝ) : ℝ := (node3 x)
private theorem sound25 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1] = (node25 n) := by
  exact (H.reverse [0,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound3 hn H)

noncomputable def node26 (x : ℝ) : ℝ := rule x [-2,-1] 1 0 ![(node1 x) * (node0 x)]
private theorem sound26 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,0] = (node26 n) := by
  calc
    P [-2,0] = _ := (congrArg P (by decide : [-2,0] = bump [-2,-1] 1)).trans (H.raise [-2,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node26]
      apply congrArg₂ (rule (n:ℝ) [-2,-1] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-2,-1] 0) * P (right [-2,-1] 0) = (node1 n) * (node0 n)
          rw [show left [-2,-1] 0=[-1] by decide,show right [-2,-1] 0=[0] by decide]
          rw [sound1 hn H, sound0 hn H]

noncomputable def node27 (x : ℝ) : Row := rowRule x [-2,-1,-1] 0 (node24 x) ![(embed ((node1 x) * (node25 x))), (embed ((node26 x) * (node0 x)))]
private theorem sound27 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node27 n)) := by
  calc
    P [-1,-1,-1] = _ := (congrArg P (by decide : [-1,-1,-1] = bump [-2,-1,-1] 0)).trans (H.raise [-2,-1,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node27, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1] 0)
      · exact (sound24 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1] 0) * P (right [-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node1 n) * (node25 n)))
          rw [show left [-2,-1,-1] 0=[-1] by decide,show right [-2,-1,-1] 0=[0,-1] by decide]
          rw [sound1 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-1,-1] 1) * P (right [-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node0 n)))
          rw [show left [-2,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1] 1=[0] by decide]
          rw [sound26 hn H, sound0 hn H, eval_embed]

noncomputable def node28 (x : ℝ) : Row := rowRule x [-1,-1,-1] 2 (node27 x) ![(embed ((node0 x) * (node25 x))), (embed ((node3 x) * (node0 x)))]
private theorem sound28 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0] = (eval (P threeBase) (P fiveBase) (node28 n)) := by
  calc
    P [-1,-1,0] = _ := (congrArg P (by decide : [-1,-1,0] = bump [-1,-1,-1] 2)).trans (H.raise [-1,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node28, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1] 2)
      · exact (sound27 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1] 0) * P (right [-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node25 n)))
          rw [show left [-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1] 0=[0,-1] by decide]
          rw [sound0 hn H, sound25 hn H, eval_embed]
        · change P (left [-1,-1,-1] 1) * P (right [-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node0 n)))
          rw [show left [-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1] 1=[0] by decide]
          rw [sound3 hn H, sound0 hn H, eval_embed]

noncomputable def node29 (x : ℝ) : Row := rowRule x [-1,-1,-1] 1 (node27 x) ![(embed ((node0 x) * (node25 x))), (embed ((node3 x) * (node0 x)))]
private theorem sound29 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-1] = (eval (P threeBase) (P fiveBase) (node29 n)) := by
  calc
    P [-1,0,-1] = _ := (congrArg P (by decide : [-1,0,-1] = bump [-1,-1,-1] 1)).trans (H.raise [-1,-1,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node29, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1] 1)
      · exact (sound27 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1] 0) * P (right [-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node25 n)))
          rw [show left [-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1] 0=[0,-1] by decide]
          rw [sound0 hn H, sound25 hn H, eval_embed]
        · change P (left [-1,-1,-1] 1) * P (right [-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node0 n)))
          rw [show left [-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1] 1=[0] by decide]
          rw [sound3 hn H, sound0 hn H, eval_embed]

noncomputable def node30 (x : ℝ) : Row := rowRule x [-2,-2,-1] 0 (node23 x) ![(embed ((node1 x) * (node2 x))), (embed ((node19 x) * (node0 x)))]
private theorem sound30 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1] = (eval (P threeBase) (P fiveBase) (node30 n)) := by
  calc
    P [-1,-2,-1] = _ := (congrArg P (by decide : [-1,-2,-1] = bump [-2,-2,-1] 0)).trans (H.raise [-2,-2,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node30, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1] 0)
      · exact (sound23 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1] 0) * P (right [-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node1 n) * (node2 n)))
          rw [show left [-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-1] 0=[-1,-1] by decide]
          rw [sound1 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-2,-1] 1) * P (right [-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node0 n)))
          rw [show left [-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-1] 1=[0] by decide]
          rw [sound19 hn H, sound0 hn H, eval_embed]

noncomputable def node31 (x : ℝ) : Row := rowRule x [-1,-2,-1] 2 (node30 x) ![(embed ((node0 x) * (node2 x))), (embed ((node2 x) * (node0 x)))]
private theorem sound31 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,0] = (eval (P threeBase) (P fiveBase) (node31 n)) := by
  calc
    P [-1,-2,0] = _ := (congrArg P (by decide : [-1,-2,0] = bump [-1,-2,-1] 2)).trans (H.raise [-1,-2,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node31, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1] 2)
      · exact (sound30 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1] 0) * P (right [-1,-2,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node2 n)))
          rw [show left [-1,-2,-1] 0=[0] by decide,show right [-1,-2,-1] 0=[-1,-1] by decide]
          rw [sound0 hn H, sound2 hn H, eval_embed]
        · change P (left [-1,-2,-1] 1) * P (right [-1,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node2 n) * (node0 n)))
          rw [show left [-1,-2,-1] 1=[-1,-1] by decide,show right [-1,-2,-1] 1=[0] by decide]
          rw [sound2 hn H, sound0 hn H, eval_embed]

noncomputable def node32 (x : ℝ) : ℝ := single x (1)
private theorem sound32 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1] = (node32 n) := by
  exact H.one (1) (by omega)

noncomputable def node33 (x : ℝ) : Row := rowRule x [-1,-2,0] 0 (node31 x) ![(embed ((node0 x) * (node3 x))), (embed ((node2 x) * (node32 x)))]
private theorem sound33 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,0] = (eval (P threeBase) (P fiveBase) (node33 n)) := by
  calc
    P [0,-2,0] = _ := (congrArg P (by decide : [0,-2,0] = bump [-1,-2,0] 0)).trans (H.raise [-1,-2,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node33, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,0] 0)
      · exact (sound31 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,0] 0) * P (right [-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node3 n)))
          rw [show left [-1,-2,0] 0=[0] by decide,show right [-1,-2,0] 0=[-1,0] by decide]
          rw [sound0 hn H, sound3 hn H, eval_embed]
        · change P (left [-1,-2,0] 1) * P (right [-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node2 n) * (node32 n)))
          rw [show left [-1,-2,0] 1=[-1,-1] by decide,show right [-1,-2,0] 1=[1] by decide]
          rw [sound2 hn H, sound32 hn H, eval_embed]

noncomputable def node34 (x : ℝ) : ℝ := rule x [-1,0] 0 0 ![(node0 x) * (node32 x)]
private theorem sound34 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0] = (node34 n) := by
  calc
    P [0,0] = _ := (congrArg P (by decide : [0,0] = bump [-1,0] 0)).trans (H.raise [-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node34]
      apply congrArg₂ (rule (n:ℝ) [-1,0] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-1,0] 0) * P (right [-1,0] 0) = (node0 n) * (node32 n)
          rw [show left [-1,0] 0=[0] by decide,show right [-1,0] 0=[1] by decide]
          rw [sound0 hn H, sound32 hn H]

noncomputable def node35 (x : ℝ) : ℝ := rule x [0,0] 1 0 ![(node32 x) * (node32 x)]
private theorem sound35 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1] = (node35 n) := by
  calc
    P [0,1] = _ := (congrArg P (by decide : [0,1] = bump [0,0] 1)).trans (H.raise [0,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node35]
      apply congrArg₂ (rule (n:ℝ) [0,0] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [0,0] 0) * P (right [0,0] 0) = (node32 n) * (node32 n)
          rw [show left [0,0] 0=[1] by decide,show right [0,0] 0=[1] by decide]
          rw [sound32 hn H]

noncomputable def node36 (x : ℝ) : Row := rowRule x [-1,-1,0] 1 (node28 x) ![(embed ((node0 x) * (node34 x))), (embed ((node3 x) * (node32 x)))]
private theorem sound36 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,0] = (eval (P threeBase) (P fiveBase) (node36 n)) := by
  calc
    P [-1,0,0] = _ := (congrArg P (by decide : [-1,0,0] = bump [-1,-1,0] 1)).trans (H.raise [-1,-1,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node36, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0] 1)
      · exact (sound28 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,0] 0) * P (right [-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node34 n)))
          rw [show left [-1,-1,0] 0=[0] by decide,show right [-1,-1,0] 0=[0,0] by decide]
          rw [sound0 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-1,0] 1) * P (right [-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node32 n)))
          rw [show left [-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,0] 1=[1] by decide]
          rw [sound3 hn H, sound32 hn H, eval_embed]

noncomputable def node37 (x : ℝ) : ℝ := (node35 x)
private theorem sound37 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0] = (node37 n) := by
  exact (H.reverse [1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound35 hn H)

noncomputable def node38 (x : ℝ) : ℝ := rule x [-1,0] 1 0 ![(node0 x) * (node32 x)]
private theorem sound38 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,1] = (node38 n) := by
  calc
    P [-1,1] = _ := (congrArg P (by decide : [-1,1] = bump [-1,0] 1)).trans (H.raise [-1,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node38]
      apply congrArg₂ (rule (n:ℝ) [-1,0] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [-1,0] 0) * P (right [-1,0] 0) = (node0 n) * (node32 n)
          rw [show left [-1,0] 0=[0] by decide,show right [-1,0] 0=[1] by decide]
          rw [sound0 hn H, sound32 hn H]

noncomputable def node39 (x : ℝ) : Row := rowRule x [-1,0,0] 0 (node36 x) ![(embed ((node0 x) * (node37 x))), (embed ((node38 x) * (node32 x)))]
private theorem sound39 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0] = (eval (P threeBase) (P fiveBase) (node39 n)) := by
  calc
    P [0,0,0] = _ := (congrArg P (by decide : [0,0,0] = bump [-1,0,0] 0)).trans (H.raise [-1,0,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node39, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0] 0)
      · exact (sound36 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,0,0] 0) * P (right [-1,0,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node37 n)))
          rw [show left [-1,0,0] 0=[0] by decide,show right [-1,0,0] 0=[1,0] by decide]
          rw [sound0 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,0,0] 1) * P (right [-1,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node32 n)))
          rw [show left [-1,0,0] 1=[-1,1] by decide,show right [-1,0,0] 1=[1] by decide]
          rw [sound38 hn H, sound32 hn H, eval_embed]

noncomputable def node40 (x : ℝ) : Row := rowRule x [0,0,0] 2 (node39 x) ![(embed ((node32 x) * (node37 x))), (embed ((node35 x) * (node32 x)))]
private theorem sound40 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1] = (eval (P threeBase) (P fiveBase) (node40 n)) := by
  calc
    P [0,0,1] = _ := (congrArg P (by decide : [0,0,1] = bump [0,0,0] 2)).trans (H.raise [0,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node40, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0] 2)
      · exact (sound39 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0] 0) * P (right [0,0,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node37 n)))
          rw [show left [0,0,0] 0=[1] by decide,show right [0,0,0] 0=[1,0] by decide]
          rw [sound32 hn H, sound37 hn H, eval_embed]
        · change P (left [0,0,0] 1) * P (right [0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node32 n)))
          rw [show left [0,0,0] 1=[0,1] by decide,show right [0,0,0] 1=[1] by decide]
          rw [sound35 hn H, sound32 hn H, eval_embed]

noncomputable def node41 (x : ℝ) : Row := rowRule x [0,0,0] 1 (node39 x) ![(embed ((node32 x) * (node37 x))), (embed ((node35 x) * (node32 x)))]
private theorem sound41 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,0] = (eval (P threeBase) (P fiveBase) (node41 n)) := by
  calc
    P [0,1,0] = _ := (congrArg P (by decide : [0,1,0] = bump [0,0,0] 1)).trans (H.raise [0,0,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node41, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0] 1)
      · exact (sound39 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0] 0) * P (right [0,0,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node37 n)))
          rw [show left [0,0,0] 0=[1] by decide,show right [0,0,0] 0=[1,0] by decide]
          rw [sound32 hn H, sound37 hn H, eval_embed]
        · change P (left [0,0,0] 1) * P (right [0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node32 n)))
          rw [show left [0,0,0] 1=[0,1] by decide,show right [0,0,0] 1=[1] by decide]
          rw [sound35 hn H, sound32 hn H, eval_embed]

noncomputable def node42 (x : ℝ) : Row := rowRule x [-1,-1,0] 0 (node28 x) ![(embed ((node0 x) * (node34 x))), (embed ((node3 x) * (node32 x)))]
private theorem sound42 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0] = (eval (P threeBase) (P fiveBase) (node42 n)) := by
  calc
    P [0,-1,0] = _ := (congrArg P (by decide : [0,-1,0] = bump [-1,-1,0] 0)).trans (H.raise [-1,-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node42, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0] 0)
      · exact (sound28 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,0] 0) * P (right [-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node34 n)))
          rw [show left [-1,-1,0] 0=[0] by decide,show right [-1,-1,0] 0=[0,0] by decide]
          rw [sound0 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-1,0] 1) * P (right [-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node32 n)))
          rw [show left [-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,0] 1=[1] by decide]
          rw [sound3 hn H, sound32 hn H, eval_embed]

noncomputable def node43 (x : ℝ) : Row := rowRule x [0,-1,0] 2 (node42 x) ![(embed ((node32 x) * (node34 x))), (embed ((node34 x) * (node32 x)))]
private theorem sound43 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,1] = (eval (P threeBase) (P fiveBase) (node43 n)) := by
  calc
    P [0,-1,1] = _ := (congrArg P (by decide : [0,-1,1] = bump [0,-1,0] 2)).trans (H.raise [0,-1,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node43, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0] 2)
      · exact (sound42 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,0] 0) * P (right [0,-1,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node34 n)))
          rw [show left [0,-1,0] 0=[1] by decide,show right [0,-1,0] 0=[0,0] by decide]
          rw [sound32 hn H, sound34 hn H, eval_embed]
        · change P (left [0,-1,0] 1) * P (right [0,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node34 n) * (node32 n)))
          rw [show left [0,-1,0] 1=[0,0] by decide,show right [0,-1,0] 1=[1] by decide]
          rw [sound34 hn H, sound32 hn H, eval_embed]

noncomputable def node44 (x : ℝ) : ℝ := single x (2)
private theorem sound44 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2] = (node44 n) := by
  exact H.one (2) (by omega)

noncomputable def node45 (x : ℝ) : Row := rowRule x [0,-1,1] 0 (node43 x) ![(embed ((node32 x) * (node35 x))), (embed ((node34 x) * (node44 x)))]
private theorem sound45 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,1] = (eval (P threeBase) (P fiveBase) (node45 n)) := by
  calc
    P [1,-1,1] = _ := (congrArg P (by decide : [1,-1,1] = bump [0,-1,1] 0)).trans (H.raise [0,-1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node45, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,1] 0)
      · exact (sound43 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,1] 0) * P (right [0,-1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node35 n)))
          rw [show left [0,-1,1] 0=[1] by decide,show right [0,-1,1] 0=[0,1] by decide]
          rw [sound32 hn H, sound35 hn H, eval_embed]
        · change P (left [0,-1,1] 1) * P (right [0,-1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node34 n) * (node44 n)))
          rw [show left [0,-1,1] 1=[0,0] by decide,show right [0,-1,1] 1=[2] by decide]
          rw [sound34 hn H, sound44 hn H, eval_embed]

noncomputable def node46 (x : ℝ) : Row := (node28 x)
private theorem sound46 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,-1] = (eval (P threeBase) (P fiveBase) (node46 n)) := by
  exact (H.reverse [0,-1,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound28 hn H)

noncomputable def node47 (x : ℝ) : Row := rowRule x [-2,-1,-1] 2 (node24 x) ![(embed ((node1 x) * (node25 x))), (embed ((node26 x) * (node0 x)))]
private theorem sound47 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,0] = (eval (P threeBase) (P fiveBase) (node47 n)) := by
  calc
    P [-2,-1,0] = _ := (congrArg P (by decide : [-2,-1,0] = bump [-2,-1,-1] 2)).trans (H.raise [-2,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node47, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1] 2)
      · exact (sound24 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1] 0) * P (right [-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node1 n) * (node25 n)))
          rw [show left [-2,-1,-1] 0=[-1] by decide,show right [-2,-1,-1] 0=[0,-1] by decide]
          rw [sound1 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-1,-1] 1) * P (right [-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node0 n)))
          rw [show left [-2,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1] 1=[0] by decide]
          rw [sound26 hn H, sound0 hn H, eval_embed]

noncomputable def node48 (x : ℝ) : Row := rowRule x [-2,-1,-1,-1] 3 (embed 0) ![(scale (node1 x) (node46 x)), (embed ((node26 x) * (node25 x))), (scale (node0 x) (node47 x))]
private theorem sound48 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,-1,0] = (eval (P threeBase) (P fiveBase) (node48 n)) := by
  calc
    P [-2,-1,-1,0] = _ := (congrArg P (by decide : [-2,-1,-1,0] = bump [-2,-1,-1,-1] 3)).trans (H.raise [-2,-1,-1,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node48, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1,-1] 0) * P (right [-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node46 n))
          rw [show left [-2,-1,-1,-1] 0=[-1] by decide,show right [-2,-1,-1,-1] 0=[0,-1,-1] by decide]
          rw [sound1 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-1,-1,-1] 1) * P (right [-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node25 n)))
          rw [show left [-2,-1,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1,-1] 1=[0,-1] by decide]
          rw [sound26 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-1,-1,-1] 2) * P (right [-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node47 n))
          rw [show left [-2,-1,-1,-1] 2=[-2,-1,0] by decide,show right [-2,-1,-1,-1] 2=[0] by decide]
          rw [sound47 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node49 (x : ℝ) : Row := rowRule x [-2,-1,-1,-1] 2 (embed 0) ![(scale (node1 x) (node46 x)), (embed ((node26 x) * (node25 x))), (scale (node0 x) (node47 x))]
private theorem sound49 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,0,-1] = (eval (P threeBase) (P fiveBase) (node49 n)) := by
  calc
    P [-2,-1,0,-1] = _ := (congrArg P (by decide : [-2,-1,0,-1] = bump [-2,-1,-1,-1] 2)).trans (H.raise [-2,-1,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node49, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1,-1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1,-1] 0) * P (right [-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node46 n))
          rw [show left [-2,-1,-1,-1] 0=[-1] by decide,show right [-2,-1,-1,-1] 0=[0,-1,-1] by decide]
          rw [sound1 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-1,-1,-1] 1) * P (right [-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node25 n)))
          rw [show left [-2,-1,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1,-1] 1=[0,-1] by decide]
          rw [sound26 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-1,-1,-1] 2) * P (right [-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node47 n))
          rw [show left [-2,-1,-1,-1] 2=[-2,-1,0] by decide,show right [-2,-1,-1,-1] 2=[0] by decide]
          rw [sound47 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node50 (x : ℝ) : Row := rowRule x [-2,-1,-1,-1] 1 (embed 0) ![(scale (node1 x) (node46 x)), (embed ((node26 x) * (node25 x))), (scale (node0 x) (node47 x))]
private theorem sound50 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,0,-1,-1] = (eval (P threeBase) (P fiveBase) (node50 n)) := by
  calc
    P [-2,0,-1,-1] = _ := (congrArg P (by decide : [-2,0,-1,-1] = bump [-2,-1,-1,-1] 1)).trans (H.raise [-2,-1,-1,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node50, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1,-1] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1,-1] 0) * P (right [-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node46 n))
          rw [show left [-2,-1,-1,-1] 0=[-1] by decide,show right [-2,-1,-1,-1] 0=[0,-1,-1] by decide]
          rw [sound1 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-1,-1,-1] 1) * P (right [-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node25 n)))
          rw [show left [-2,-1,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1,-1] 1=[0,-1] by decide]
          rw [sound26 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-1,-1,-1] 2) * P (right [-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node47 n))
          rw [show left [-2,-1,-1,-1] 2=[-2,-1,0] by decide,show right [-2,-1,-1,-1] 2=[0] by decide]
          rw [sound47 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node51 (x : ℝ) : Row := (node31 x)
private theorem sound51 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,-1] = (eval (P threeBase) (P fiveBase) (node51 n)) := by
  exact (H.reverse [0,-2,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound31 hn H)

noncomputable def node52 (x : ℝ) : Row := rowRule x [-1,-1,-2,-1] 3 (embed 0) ![(scale (node0 x) (node51 x)), (embed ((node3 x) * (node2 x))), (scale (node0 x) (node27 x))]
private theorem sound52 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-2,0] = (eval (P threeBase) (P fiveBase) (node52 n)) := by
  calc
    P [-1,-1,-2,0] = _ := (congrArg P (by decide : [-1,-1,-2,0] = bump [-1,-1,-2,-1] 3)).trans (H.raise [-1,-1,-2,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node52, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,-1] 0) * P (right [-1,-1,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node51 n))
          rw [show left [-1,-1,-2,-1] 0=[0] by decide,show right [-1,-1,-2,-1] 0=[0,-2,-1] by decide]
          rw [sound0 hn H, sound51 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1] 1) * P (right [-1,-1,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node2 n)))
          rw [show left [-1,-1,-2,-1] 1=[-1,0] by decide,show right [-1,-1,-2,-1] 1=[-1,-1] by decide]
          rw [sound3 hn H, sound2 hn H, eval_embed]
        · change P (left [-1,-1,-2,-1] 2) * P (right [-1,-1,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node27 n))
          rw [show left [-1,-1,-2,-1] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,-1] 2=[0] by decide]
          rw [sound27 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node53 (x : ℝ) : Row := rowRule x [-2,-1,-1,-1] 0 (embed 0) ![(scale (node1 x) (node46 x)), (embed ((node26 x) * (node25 x))), (scale (node0 x) (node47 x))]
private theorem sound53 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node53 n)) := by
  calc
    P [-1,-1,-1,-1] = _ := (congrArg P (by decide : [-1,-1,-1,-1] = bump [-2,-1,-1,-1] 0)).trans (H.raise [-2,-1,-1,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node53, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1,-1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1,-1] 0) * P (right [-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node46 n))
          rw [show left [-2,-1,-1,-1] 0=[-1] by decide,show right [-2,-1,-1,-1] 0=[0,-1,-1] by decide]
          rw [sound1 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-1,-1,-1] 1) * P (right [-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node25 n)))
          rw [show left [-2,-1,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1,-1] 1=[0,-1] by decide]
          rw [sound26 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-1,-1,-1] 2) * P (right [-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node47 n))
          rw [show left [-2,-1,-1,-1] 2=[-2,-1,0] by decide,show right [-2,-1,-1,-1] 2=[0] by decide]
          rw [sound47 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node54 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1] 3 (embed 0) ![(scale (node0 x) (node46 x)), (embed ((node3 x) * (node25 x))), (scale (node0 x) (node28 x))]
private theorem sound54 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,0] = (eval (P threeBase) (P fiveBase) (node54 n)) := by
  calc
    P [-1,-1,-1,0] = _ := (congrArg P (by decide : [-1,-1,-1,0] = bump [-1,-1,-1,-1] 3)).trans (H.raise [-1,-1,-1,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node54, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1] 0) * P (right [-1,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node46 n))
          rw [show left [-1,-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1,-1] 0=[0,-1,-1] by decide]
          rw [sound0 hn H, sound46 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1] 1) * P (right [-1,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node25 n)))
          rw [show left [-1,-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1,-1] 1=[0,-1] by decide]
          rw [sound3 hn H, sound25 hn H, eval_embed]
        · change P (left [-1,-1,-1,-1] 2) * P (right [-1,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node28 n))
          rw [show left [-1,-1,-1,-1] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1] 2=[0] by decide]
          rw [sound28 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node55 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1] 2 (embed 0) ![(scale (node0 x) (node46 x)), (embed ((node3 x) * (node25 x))), (scale (node0 x) (node28 x))]
private theorem sound55 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,-1] = (eval (P threeBase) (P fiveBase) (node55 n)) := by
  calc
    P [-1,-1,0,-1] = _ := (congrArg P (by decide : [-1,-1,0,-1] = bump [-1,-1,-1,-1] 2)).trans (H.raise [-1,-1,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node55, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1] 0) * P (right [-1,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node46 n))
          rw [show left [-1,-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1,-1] 0=[0,-1,-1] by decide]
          rw [sound0 hn H, sound46 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1] 1) * P (right [-1,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node25 n)))
          rw [show left [-1,-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1,-1] 1=[0,-1] by decide]
          rw [sound3 hn H, sound25 hn H, eval_embed]
        · change P (left [-1,-1,-1,-1] 2) * P (right [-1,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node28 n))
          rw [show left [-1,-1,-1,-1] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1] 2=[0] by decide]
          rw [sound28 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node56 (x : ℝ) : Row := rowRule x [-1,-2,-1,-1] 2 (embed 0) ![(scale (node0 x) (node27 x)), (embed ((node2 x) * (node25 x))), (scale (node0 x) (node31 x))]
private theorem sound56 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,0,-1] = (eval (P threeBase) (P fiveBase) (node56 n)) := by
  calc
    P [-1,-2,0,-1] = _ := (congrArg P (by decide : [-1,-2,0,-1] = bump [-1,-2,-1,-1] 2)).trans (H.raise [-1,-2,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node56, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,-1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,-1] 0) * P (right [-1,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node27 n))
          rw [show left [-1,-2,-1,-1] 0=[0] by decide,show right [-1,-2,-1,-1] 0=[-1,-1,-1] by decide]
          rw [sound0 hn H, sound27 hn H, eval_scale]
        · change P (left [-1,-2,-1,-1] 1) * P (right [-1,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node2 n) * (node25 n)))
          rw [show left [-1,-2,-1,-1] 1=[-1,-1] by decide,show right [-1,-2,-1,-1] 1=[0,-1] by decide]
          rw [sound2 hn H, sound25 hn H, eval_embed]
        · change P (left [-1,-2,-1,-1] 2) * P (right [-1,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node31 n))
          rw [show left [-1,-2,-1,-1] 2=[-1,-2,0] by decide,show right [-1,-2,-1,-1] 2=[0] by decide]
          rw [sound31 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node57 (x : ℝ) : Row := (node56 x)
private theorem sound57 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-2,-1] = (eval (P threeBase) (P fiveBase) (node57 n)) := by
  exact (H.reverse [-1,0,-2,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound56 hn H)

noncomputable def node58 (x : ℝ) : Row := rowRule x [-1,-1,-2,0] 1 (embed 0) ![(scale (node0 x) (node33 x)), (embed ((node3 x) * (node3 x))), (scale (node32 x) (node27 x))]
private theorem sound58 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-2,0] = (eval (P threeBase) (P fiveBase) (node58 n)) := by
  calc
    P [-1,0,-2,0] = _ := (congrArg P (by decide : [-1,0,-2,0] = bump [-1,-1,-2,0] 1)).trans (H.raise [-1,-1,-2,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node58, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,0] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,0] 0) * P (right [-1,-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node33 n))
          rw [show left [-1,-1,-2,0] 0=[0] by decide,show right [-1,-1,-2,0] 0=[0,-2,0] by decide]
          rw [sound0 hn H, sound33 hn H, eval_scale]
        · change P (left [-1,-1,-2,0] 1) * P (right [-1,-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node3 n)))
          rw [show left [-1,-1,-2,0] 1=[-1,0] by decide,show right [-1,-1,-2,0] 1=[-1,0] by decide]
          rw [sound3 hn H, eval_embed]
        · change P (left [-1,-1,-2,0] 2) * P (right [-1,-1,-2,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node27 n))
          rw [show left [-1,-1,-2,0] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,0] 2=[1] by decide]
          rw [sound27 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node59 (x : ℝ) : Row := rowRule x [-1,-2,-1,0] 0 (embed 0) ![(scale (node0 x) (node28 x)), (embed ((node2 x) * (node34 x))), (scale (node32 x) (node31 x))]
private theorem sound59 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,-1,0] = (eval (P threeBase) (P fiveBase) (node59 n)) := by
  calc
    P [0,-2,-1,0] = _ := (congrArg P (by decide : [0,-2,-1,0] = bump [-1,-2,-1,0] 0)).trans (H.raise [-1,-2,-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node59, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,0] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,0] 0) * P (right [-1,-2,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node28 n))
          rw [show left [-1,-2,-1,0] 0=[0] by decide,show right [-1,-2,-1,0] 0=[-1,-1,0] by decide]
          rw [sound0 hn H, sound28 hn H, eval_scale]
        · change P (left [-1,-2,-1,0] 1) * P (right [-1,-2,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node2 n) * (node34 n)))
          rw [show left [-1,-2,-1,0] 1=[-1,-1] by decide,show right [-1,-2,-1,0] 1=[0,0] by decide]
          rw [sound2 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-2,-1,0] 2) * P (right [-1,-2,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node31 n))
          rw [show left [-1,-2,-1,0] 2=[-1,-2,0] by decide,show right [-1,-2,-1,0] 2=[1] by decide]
          rw [sound31 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node60 (x : ℝ) : Row := rowRule x [-1,-2,-1,-1] 3 (embed 0) ![(scale (node0 x) (node27 x)), (embed ((node2 x) * (node25 x))), (scale (node0 x) (node31 x))]
private theorem sound60 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1,0] = (eval (P threeBase) (P fiveBase) (node60 n)) := by
  calc
    P [-1,-2,-1,0] = _ := (congrArg P (by decide : [-1,-2,-1,0] = bump [-1,-2,-1,-1] 3)).trans (H.raise [-1,-2,-1,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node60, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,-1] 0) * P (right [-1,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node27 n))
          rw [show left [-1,-2,-1,-1] 0=[0] by decide,show right [-1,-2,-1,-1] 0=[-1,-1,-1] by decide]
          rw [sound0 hn H, sound27 hn H, eval_scale]
        · change P (left [-1,-2,-1,-1] 1) * P (right [-1,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node2 n) * (node25 n)))
          rw [show left [-1,-2,-1,-1] 1=[-1,-1] by decide,show right [-1,-2,-1,-1] 1=[0,-1] by decide]
          rw [sound2 hn H, sound25 hn H, eval_embed]
        · change P (left [-1,-2,-1,-1] 2) * P (right [-1,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node31 n))
          rw [show left [-1,-2,-1,-1] 2=[-1,-2,0] by decide,show right [-1,-2,-1,-1] 2=[0] by decide]
          rw [sound31 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node61 (x : ℝ) : Row := (node60 x)
private theorem sound61 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,-2,-1] = (eval (P threeBase) (P fiveBase) (node61 n)) := by
  exact (H.reverse [0,-1,-2,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound60 hn H)

noncomputable def node62 (_x : ℝ) : Row := baseFive
private theorem sound62 {n : ℕ} {P : Shift → ℝ} (_hn : 7≤n) (_H : Laws n P) : P [-2,-2,-2,-2,-2] = (eval (P threeBase) (P fiveBase) (node62 n)) := by
  symm; exact eval_five _ _

noncomputable def node63 (x : ℝ) : Row := (node23 x)
private theorem sound63 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-2] = (eval (P threeBase) (P fiveBase) (node63 n)) := by
  exact (H.reverse [-1,-2,-2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound23 hn H)

noncomputable def node64 (x : ℝ) : Row := rowRule x [-2,-2,-2,-2] 3 (embed 0) ![(scale (node1 x) (node63 x)), (embed ((node19 x) * (node20 x))), (scale (node1 x) (node23 x))]
private theorem sound64 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-2,-1] = (eval (P threeBase) (P fiveBase) (node64 n)) := by
  calc
    P [-2,-2,-2,-1] = _ := (congrArg P (by decide : [-2,-2,-2,-1] = bump [-2,-2,-2,-2] 3)).trans (H.raise [-2,-2,-2,-2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node64, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-2] 0) * P (right [-2,-2,-2,-2] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node63 n))
          rw [show left [-2,-2,-2,-2] 0=[-1] by decide,show right [-2,-2,-2,-2] 0=[-1,-2,-2] by decide]
          rw [sound1 hn H, sound63 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2] 1) * P (right [-2,-2,-2,-2] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node20 n)))
          rw [show left [-2,-2,-2,-2] 1=[-2,-1] by decide,show right [-2,-2,-2,-2] 1=[-1,-2] by decide]
          rw [sound19 hn H, sound20 hn H, eval_embed]
        · change P (left [-2,-2,-2,-2] 2) * P (right [-2,-2,-2,-2] 2) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node23 n))
          rw [show left [-2,-2,-2,-2] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-2] 2=[-1] by decide]
          rw [sound23 hn H, sound1 hn H, eval_scale]; ring

noncomputable def node65 (x : ℝ) : Row := (node64 x)
private theorem sound65 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-2,-2] = (eval (P threeBase) (P fiveBase) (node65 n)) := by
  exact (H.reverse [-1,-2,-2,-2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound64 hn H)

noncomputable def node66 (x : ℝ) : Row := rowRule x [-2,-2,-2,-2,-2] 4 (node62 x) ![(scale (node1 x) (node65 x)), (scale (node19 x) (node63 x)), (scale (node20 x) (node23 x)), (scale (node1 x) (node64 x))]
private theorem sound66 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-2,-2,-1] = (eval (P threeBase) (P fiveBase) (node66 n)) := by
  calc
    P [-2,-2,-2,-2,-1] = _ := (congrArg P (by decide : [-2,-2,-2,-2,-1] = bump [-2,-2,-2,-2,-2] 4)).trans (H.raise [-2,-2,-2,-2,-2] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node66, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-2,-2] 4)
      · exact (sound62 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-2,-2] 0) * P (right [-2,-2,-2,-2,-2] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node65 n))
          rw [show left [-2,-2,-2,-2,-2] 0=[-1] by decide,show right [-2,-2,-2,-2,-2] 0=[-1,-2,-2,-2] by decide]
          rw [sound1 hn H, sound65 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2,-2] 1) * P (right [-2,-2,-2,-2,-2] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node63 n))
          rw [show left [-2,-2,-2,-2,-2] 1=[-2,-1] by decide,show right [-2,-2,-2,-2,-2] 1=[-1,-2,-2] by decide]
          rw [sound19 hn H, sound63 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2,-2] 2) * P (right [-2,-2,-2,-2,-2] 2) = eval (P threeBase) (P fiveBase) (scale (node20 n) (node23 n))
          rw [show left [-2,-2,-2,-2,-2] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-2,-2] 2=[-1,-2] by decide]
          rw [sound23 hn H, sound20 hn H, eval_scale]; ring
        · change P (left [-2,-2,-2,-2,-2] 3) * P (right [-2,-2,-2,-2,-2] 3) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node64 n))
          rw [show left [-2,-2,-2,-2,-2] 3=[-2,-2,-2,-1] by decide,show right [-2,-2,-2,-2,-2] 3=[-1] by decide]
          rw [sound64 hn H, sound1 hn H, eval_scale]; ring

noncomputable def node67 (x : ℝ) : Row := rowRule x [-2,-2,-2,-1] 0 (embed 0) ![(scale (node1 x) (node30 x)), (embed ((node19 x) * (node2 x))), (scale (node0 x) (node23 x))]
private theorem sound67 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-2,-1] = (eval (P threeBase) (P fiveBase) (node67 n)) := by
  calc
    P [-1,-2,-2,-1] = _ := (congrArg P (by decide : [-1,-2,-2,-1] = bump [-2,-2,-2,-1] 0)).trans (H.raise [-2,-2,-2,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node67, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-1] 0) * P (right [-2,-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node30 n))
          rw [show left [-2,-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-2,-1] 0=[-1,-2,-1] by decide]
          rw [sound1 hn H, sound30 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1] 1) * P (right [-2,-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node2 n)))
          rw [show left [-2,-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-1] 1=[-1,-1] by decide]
          rw [sound19 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-2,-2,-1] 2) * P (right [-2,-2,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node23 n))
          rw [show left [-2,-2,-2,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-1] 2=[0] by decide]
          rw [sound23 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node68 (x : ℝ) : Row := rowRule x [-2,-2,-2,-2,-1] 3 (node66 x) ![(scale (node1 x) (node67 x)), (scale (node19 x) (node30 x)), (scale (node2 x) (node23 x)), (scale (node0 x) (node64 x))]
private theorem sound68 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node68 n)) := by
  calc
    P [-2,-2,-2,-1,-1] = _ := (congrArg P (by decide : [-2,-2,-2,-1,-1] = bump [-2,-2,-2,-2,-1] 3)).trans (H.raise [-2,-2,-2,-2,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node68, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-2,-1] 3)
      · exact (sound66 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-2,-1] 0) * P (right [-2,-2,-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node67 n))
          rw [show left [-2,-2,-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-2,-2,-1] 0=[-1,-2,-2,-1] by decide]
          rw [sound1 hn H, sound67 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2,-1] 1) * P (right [-2,-2,-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node30 n))
          rw [show left [-2,-2,-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-2,-1] 1=[-1,-2,-1] by decide]
          rw [sound19 hn H, sound30 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2,-1] 2) * P (right [-2,-2,-2,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node23 n))
          rw [show left [-2,-2,-2,-2,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-2,-1] 2=[-1,-1] by decide]
          rw [sound23 hn H, sound2 hn H, eval_scale]; ring
        · change P (left [-2,-2,-2,-2,-1] 3) * P (right [-2,-2,-2,-2,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node64 n))
          rw [show left [-2,-2,-2,-2,-1] 3=[-2,-2,-2,-1] by decide,show right [-2,-2,-2,-2,-1] 3=[0] by decide]
          rw [sound64 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node69 (x : ℝ) : Row := rowRule x [-2,-2,-1] 2 (node23 x) ![(embed ((node1 x) * (node2 x))), (embed ((node19 x) * (node0 x)))]
private theorem sound69 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,0] = (eval (P threeBase) (P fiveBase) (node69 n)) := by
  calc
    P [-2,-2,0] = _ := (congrArg P (by decide : [-2,-2,0] = bump [-2,-2,-1] 2)).trans (H.raise [-2,-2,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node69, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1] 2)
      · exact (sound23 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1] 0) * P (right [-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (embed ((node1 n) * (node2 n)))
          rw [show left [-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-1] 0=[-1,-1] by decide]
          rw [sound1 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-2,-1] 1) * P (right [-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node0 n)))
          rw [show left [-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-1] 1=[0] by decide]
          rw [sound19 hn H, sound0 hn H, eval_embed]

noncomputable def node70 (x : ℝ) : Row := rowRule x [-2,-2,-1,-1] 0 (embed 0) ![(scale (node1 x) (node27 x)), (embed ((node19 x) * (node25 x))), (scale (node0 x) (node69 x))]
private theorem sound70 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node70 n)) := by
  calc
    P [-1,-2,-1,-1] = _ := (congrArg P (by decide : [-1,-2,-1,-1] = bump [-2,-2,-1,-1] 0)).trans (H.raise [-2,-2,-1,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node70, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1,-1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1,-1] 0) * P (right [-2,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node27 n))
          rw [show left [-2,-2,-1,-1] 0=[-1] by decide,show right [-2,-2,-1,-1] 0=[-1,-1,-1] by decide]
          rw [sound1 hn H, sound27 hn H, eval_scale]
        · change P (left [-2,-2,-1,-1] 1) * P (right [-2,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node25 n)))
          rw [show left [-2,-2,-1,-1] 1=[-2,-1] by decide,show right [-2,-2,-1,-1] 1=[0,-1] by decide]
          rw [sound19 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-2,-1,-1] 2) * P (right [-2,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node69 n))
          rw [show left [-2,-2,-1,-1] 2=[-2,-2,0] by decide,show right [-2,-2,-1,-1] 2=[0] by decide]
          rw [sound69 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node71 (x : ℝ) : Row := rowRule x [-2,-2,-2,-1] 3 (embed 0) ![(scale (node1 x) (node30 x)), (embed ((node19 x) * (node2 x))), (scale (node0 x) (node23 x))]
private theorem sound71 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-2,0] = (eval (P threeBase) (P fiveBase) (node71 n)) := by
  calc
    P [-2,-2,-2,0] = _ := (congrArg P (by decide : [-2,-2,-2,0] = bump [-2,-2,-2,-1] 3)).trans (H.raise [-2,-2,-2,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node71, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-1] 0) * P (right [-2,-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node30 n))
          rw [show left [-2,-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-2,-1] 0=[-1,-2,-1] by decide]
          rw [sound1 hn H, sound30 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1] 1) * P (right [-2,-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node2 n)))
          rw [show left [-2,-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-1] 1=[-1,-1] by decide]
          rw [sound19 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-2,-2,-1] 2) * P (right [-2,-2,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node23 n))
          rw [show left [-2,-2,-2,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-1] 2=[0] by decide]
          rw [sound23 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node72 (x : ℝ) : Row := rowRule x [-2,-2,-2,-1,-1] 2 (node68 x) ![(scale (node1 x) (node70 x)), (scale (node19 x) (node27 x)), (scale (node25 x) (node23 x)), (scale (node0 x) (node71 x))]
private theorem sound72 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node72 n)) := by
  calc
    P [-2,-2,-1,-1,-1] = _ := (congrArg P (by decide : [-2,-2,-1,-1,-1] = bump [-2,-2,-2,-1,-1] 2)).trans (H.raise [-2,-2,-2,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node72, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-1,-1] 2)
      · exact (sound68 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-1,-1] 0) * P (right [-2,-2,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node70 n))
          rw [show left [-2,-2,-2,-1,-1] 0=[-1] by decide,show right [-2,-2,-2,-1,-1] 0=[-1,-2,-1,-1] by decide]
          rw [sound1 hn H, sound70 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1,-1] 1) * P (right [-2,-2,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node27 n))
          rw [show left [-2,-2,-2,-1,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-1,-1] 1=[-1,-1,-1] by decide]
          rw [sound19 hn H, sound27 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1,-1] 2) * P (right [-2,-2,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node23 n))
          rw [show left [-2,-2,-2,-1,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-1,-1] 2=[0,-1] by decide]
          rw [sound23 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-2,-2,-2,-1,-1] 3) * P (right [-2,-2,-2,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node71 n))
          rw [show left [-2,-2,-2,-1,-1] 3=[-2,-2,-2,0] by decide,show right [-2,-2,-2,-1,-1] 3=[0] by decide]
          rw [sound71 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node73 (x : ℝ) : Row := rowRule x [-2,-2,-1,-1] 3 (embed 0) ![(scale (node1 x) (node27 x)), (embed ((node19 x) * (node25 x))), (scale (node0 x) (node69 x))]
private theorem sound73 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-1,0] = (eval (P threeBase) (P fiveBase) (node73 n)) := by
  calc
    P [-2,-2,-1,0] = _ := (congrArg P (by decide : [-2,-2,-1,0] = bump [-2,-2,-1,-1] 3)).trans (H.raise [-2,-2,-1,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node73, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1,-1] 0) * P (right [-2,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node27 n))
          rw [show left [-2,-2,-1,-1] 0=[-1] by decide,show right [-2,-2,-1,-1] 0=[-1,-1,-1] by decide]
          rw [sound1 hn H, sound27 hn H, eval_scale]
        · change P (left [-2,-2,-1,-1] 1) * P (right [-2,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node25 n)))
          rw [show left [-2,-2,-1,-1] 1=[-2,-1] by decide,show right [-2,-2,-1,-1] 1=[0,-1] by decide]
          rw [sound19 hn H, sound25 hn H, eval_embed]
        · change P (left [-2,-2,-1,-1] 2) * P (right [-2,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node69 n))
          rw [show left [-2,-2,-1,-1] 2=[-2,-2,0] by decide,show right [-2,-2,-1,-1] 2=[0] by decide]
          rw [sound69 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node74 (x : ℝ) : Row := rowRule x [-2,-2,-1,-1,-1] 1 (node72 x) ![(scale (node1 x) (node53 x)), (scale (node19 x) (node46 x)), (scale (node25 x) (node69 x)), (scale (node0 x) (node73 x))]
private theorem sound74 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node74 n)) := by
  calc
    P [-2,-1,-1,-1,-1] = _ := (congrArg P (by decide : [-2,-1,-1,-1,-1] = bump [-2,-2,-1,-1,-1] 1)).trans (H.raise [-2,-2,-1,-1,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node74, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1,-1,-1] 1)
      · exact (sound72 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1,-1,-1] 0) * P (right [-2,-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node53 n))
          rw [show left [-2,-2,-1,-1,-1] 0=[-1] by decide,show right [-2,-2,-1,-1,-1] 0=[-1,-1,-1,-1] by decide]
          rw [sound1 hn H, sound53 hn H, eval_scale]
        · change P (left [-2,-2,-1,-1,-1] 1) * P (right [-2,-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node46 n))
          rw [show left [-2,-2,-1,-1,-1] 1=[-2,-1] by decide,show right [-2,-2,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound19 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-2,-1,-1,-1] 2) * P (right [-2,-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node69 n))
          rw [show left [-2,-2,-1,-1,-1] 2=[-2,-2,0] by decide,show right [-2,-2,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound69 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-2,-2,-1,-1,-1] 3) * P (right [-2,-2,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node73 n))
          rw [show left [-2,-2,-1,-1,-1] 3=[-2,-2,-1,0] by decide,show right [-2,-2,-1,-1,-1] 3=[0] by decide]
          rw [sound73 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node75 (x : ℝ) : Row := (node54 x)
private theorem sound75 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node75 n)) := by
  exact (H.reverse [0,-1,-1,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound54 hn H)

noncomputable def node76 (x : ℝ) : Row := rowRule x [-2,-1,-1,-1,-1] 0 (node74 x) ![(scale (node1 x) (node75 x)), (scale (node26 x) (node46 x)), (scale (node25 x) (node47 x)), (scale (node0 x) (node48 x))]
private theorem sound76 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node76 n)) := by
  calc
    P [-1,-1,-1,-1,-1] = _ := (congrArg P (by decide : [-1,-1,-1,-1,-1] = bump [-2,-1,-1,-1,-1] 0)).trans (H.raise [-2,-1,-1,-1,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node76, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-1,-1,-1] 0)
      · exact (sound74 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-1,-1,-1,-1] 0) * P (right [-2,-1,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node75 n))
          rw [show left [-2,-1,-1,-1,-1] 0=[-1] by decide,show right [-2,-1,-1,-1,-1] 0=[0,-1,-1,-1] by decide]
          rw [sound1 hn H, sound75 hn H, eval_scale]
        · change P (left [-2,-1,-1,-1,-1] 1) * P (right [-2,-1,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node26 n) (node46 n))
          rw [show left [-2,-1,-1,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound26 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-1,-1,-1,-1] 2) * P (right [-2,-1,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node47 n))
          rw [show left [-2,-1,-1,-1,-1] 2=[-2,-1,0] by decide,show right [-2,-1,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound47 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-2,-1,-1,-1,-1] 3) * P (right [-2,-1,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node48 n))
          rw [show left [-2,-1,-1,-1,-1] 3=[-2,-1,-1,0] by decide,show right [-2,-1,-1,-1,-1] 3=[0] by decide]
          rw [sound48 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node77 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1,-1] 4 (node76 x) ![(scale (node0 x) (node75 x)), (scale (node3 x) (node46 x)), (scale (node25 x) (node28 x)), (scale (node0 x) (node54 x))]
private theorem sound77 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,-1,0] = (eval (P threeBase) (P fiveBase) (node77 n)) := by
  calc
    P [-1,-1,-1,-1,0] = _ := (congrArg P (by decide : [-1,-1,-1,-1,0] = bump [-1,-1,-1,-1,-1] 4)).trans (H.raise [-1,-1,-1,-1,-1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node77, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1,-1] 4)
      · exact (sound76 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1,-1] 0) * P (right [-1,-1,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node75 n))
          rw [show left [-1,-1,-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1,-1,-1] 0=[0,-1,-1,-1] by decide]
          rw [sound0 hn H, sound75 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,-1] 1) * P (right [-1,-1,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node46 n))
          rw [show left [-1,-1,-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound3 hn H, sound46 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,-1] 2) * P (right [-1,-1,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node28 n))
          rw [show left [-1,-1,-1,-1,-1] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound28 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-1,-1] 3) * P (right [-1,-1,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node54 n))
          rw [show left [-1,-1,-1,-1,-1] 3=[-1,-1,-1,0] by decide,show right [-1,-1,-1,-1,-1] 3=[0] by decide]
          rw [sound54 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node78 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1,-1] 3 (node76 x) ![(scale (node0 x) (node75 x)), (scale (node3 x) (node46 x)), (scale (node25 x) (node28 x)), (scale (node0 x) (node54 x))]
private theorem sound78 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,0,-1] = (eval (P threeBase) (P fiveBase) (node78 n)) := by
  calc
    P [-1,-1,-1,0,-1] = _ := (congrArg P (by decide : [-1,-1,-1,0,-1] = bump [-1,-1,-1,-1,-1] 3)).trans (H.raise [-1,-1,-1,-1,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node78, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1,-1] 3)
      · exact (sound76 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1,-1] 0) * P (right [-1,-1,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node75 n))
          rw [show left [-1,-1,-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1,-1,-1] 0=[0,-1,-1,-1] by decide]
          rw [sound0 hn H, sound75 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,-1] 1) * P (right [-1,-1,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node46 n))
          rw [show left [-1,-1,-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound3 hn H, sound46 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,-1] 2) * P (right [-1,-1,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node28 n))
          rw [show left [-1,-1,-1,-1,-1] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound28 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-1,-1] 3) * P (right [-1,-1,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node54 n))
          rw [show left [-1,-1,-1,-1,-1] 3=[-1,-1,-1,0] by decide,show right [-1,-1,-1,-1,-1] 3=[0] by decide]
          rw [sound54 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node79 (x : ℝ) : Row := rowRule x [-2,-2,-1,-1,-1] 0 (node72 x) ![(scale (node1 x) (node53 x)), (scale (node19 x) (node46 x)), (scale (node25 x) (node69 x)), (scale (node0 x) (node73 x))]
private theorem sound79 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1,-1,-1] = (eval (P threeBase) (P fiveBase) (node79 n)) := by
  calc
    P [-1,-2,-1,-1,-1] = _ := (congrArg P (by decide : [-1,-2,-1,-1,-1] = bump [-2,-2,-1,-1,-1] 0)).trans (H.raise [-2,-2,-1,-1,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node79, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1,-1,-1] 0)
      · exact (sound72 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1,-1,-1] 0) * P (right [-2,-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node53 n))
          rw [show left [-2,-2,-1,-1,-1] 0=[-1] by decide,show right [-2,-2,-1,-1,-1] 0=[-1,-1,-1,-1] by decide]
          rw [sound1 hn H, sound53 hn H, eval_scale]
        · change P (left [-2,-2,-1,-1,-1] 1) * P (right [-2,-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node46 n))
          rw [show left [-2,-2,-1,-1,-1] 1=[-2,-1] by decide,show right [-2,-2,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound19 hn H, sound46 hn H, eval_scale]
        · change P (left [-2,-2,-1,-1,-1] 2) * P (right [-2,-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node69 n))
          rw [show left [-2,-2,-1,-1,-1] 2=[-2,-2,0] by decide,show right [-2,-2,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound69 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-2,-2,-1,-1,-1] 3) * P (right [-2,-2,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node73 n))
          rw [show left [-2,-2,-1,-1,-1] 3=[-2,-2,-1,0] by decide,show right [-2,-2,-1,-1,-1] 3=[0] by decide]
          rw [sound73 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node80 (x : ℝ) : Row := (node79 x)
private theorem sound80 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,-2,-1] = (eval (P threeBase) (P fiveBase) (node80 n)) := by
  exact (H.reverse [-1,-1,-1,-2,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound79 hn H)

noncomputable def node81 (x : ℝ) : Row := rowRule x [-1,-1,-1,-2,-1] 4 (node80 x) ![(scale (node0 x) (node61 x)), (scale (node3 x) (node51 x)), (scale (node2 x) (node28 x)), (scale (node0 x) (node53 x))]
private theorem sound81 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,-2,0] = (eval (P threeBase) (P fiveBase) (node81 n)) := by
  calc
    P [-1,-1,-1,-2,0] = _ := (congrArg P (by decide : [-1,-1,-1,-2,0] = bump [-1,-1,-1,-2,-1] 4)).trans (H.raise [-1,-1,-1,-2,-1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node81, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-2,-1] 4)
      · exact (sound80 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-2,-1] 0) * P (right [-1,-1,-1,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node61 n))
          rw [show left [-1,-1,-1,-2,-1] 0=[0] by decide,show right [-1,-1,-1,-2,-1] 0=[0,-1,-2,-1] by decide]
          rw [sound0 hn H, sound61 hn H, eval_scale]
        · change P (left [-1,-1,-1,-2,-1] 1) * P (right [-1,-1,-1,-2,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node51 n))
          rw [show left [-1,-1,-1,-2,-1] 1=[-1,0] by decide,show right [-1,-1,-1,-2,-1] 1=[0,-2,-1] by decide]
          rw [sound3 hn H, sound51 hn H, eval_scale]
        · change P (left [-1,-1,-1,-2,-1] 2) * P (right [-1,-1,-1,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node28 n))
          rw [show left [-1,-1,-1,-2,-1] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-2,-1] 2=[-1,-1] by decide]
          rw [sound28 hn H, sound2 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-2,-1] 3) * P (right [-1,-1,-1,-2,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node53 n))
          rw [show left [-1,-1,-1,-2,-1] 3=[-1,-1,-1,-1] by decide,show right [-1,-1,-1,-2,-1] 3=[0] by decide]
          rw [sound53 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node82 (x : ℝ) : Row := (node59 x)
private theorem sound82 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,-2,0] = (eval (P threeBase) (P fiveBase) (node82 n)) := by
  exact (H.reverse [0,-1,-2,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound59 hn H)

noncomputable def node83 (x : ℝ) : Row := rowRule x [-1,-1,-1,-2,0] 2 (node81 x) ![(scale (node0 x) (node82 x)), (scale (node3 x) (node33 x)), (scale (node3 x) (node28 x)), (scale (node32 x) (node53 x))]
private theorem sound83 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,-2,0] = (eval (P threeBase) (P fiveBase) (node83 n)) := by
  calc
    P [-1,-1,0,-2,0] = _ := (congrArg P (by decide : [-1,-1,0,-2,0] = bump [-1,-1,-1,-2,0] 2)).trans (H.raise [-1,-1,-1,-2,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node83, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-2,0] 2)
      · exact (sound81 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-2,0] 0) * P (right [-1,-1,-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node82 n))
          rw [show left [-1,-1,-1,-2,0] 0=[0] by decide,show right [-1,-1,-1,-2,0] 0=[0,-1,-2,0] by decide]
          rw [sound0 hn H, sound82 hn H, eval_scale]
        · change P (left [-1,-1,-1,-2,0] 1) * P (right [-1,-1,-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node33 n))
          rw [show left [-1,-1,-1,-2,0] 1=[-1,0] by decide,show right [-1,-1,-1,-2,0] 1=[0,-2,0] by decide]
          rw [sound3 hn H, sound33 hn H, eval_scale]
        · change P (left [-1,-1,-1,-2,0] 2) * P (right [-1,-1,-1,-2,0] 2) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node28 n))
          rw [show left [-1,-1,-1,-2,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-2,0] 2=[-1,0] by decide]
          rw [sound28 hn H, sound3 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-2,0] 3) * P (right [-1,-1,-1,-2,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node53 n))
          rw [show left [-1,-1,-1,-2,0] 3=[-1,-1,-1,-1] by decide,show right [-1,-1,-1,-2,0] 3=[1] by decide]
          rw [sound53 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node84 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1,-1] 2 (node76 x) ![(scale (node0 x) (node75 x)), (scale (node3 x) (node46 x)), (scale (node25 x) (node28 x)), (scale (node0 x) (node54 x))]
private theorem sound84 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,-1,-1] = (eval (P threeBase) (P fiveBase) (node84 n)) := by
  calc
    P [-1,-1,0,-1,-1] = _ := (congrArg P (by decide : [-1,-1,0,-1,-1] = bump [-1,-1,-1,-1,-1] 2)).trans (H.raise [-1,-1,-1,-1,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node84, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1,-1] 2)
      · exact (sound76 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1,-1] 0) * P (right [-1,-1,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node75 n))
          rw [show left [-1,-1,-1,-1,-1] 0=[0] by decide,show right [-1,-1,-1,-1,-1] 0=[0,-1,-1,-1] by decide]
          rw [sound0 hn H, sound75 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,-1] 1) * P (right [-1,-1,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node46 n))
          rw [show left [-1,-1,-1,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound3 hn H, sound46 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,-1] 2) * P (right [-1,-1,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node28 n))
          rw [show left [-1,-1,-1,-1,-1] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound28 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-1,-1] 3) * P (right [-1,-1,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node54 n))
          rw [show left [-1,-1,-1,-1,-1] 3=[-1,-1,-1,0] by decide,show right [-1,-1,-1,-1,-1] 3=[0] by decide]
          rw [sound54 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node85 (x : ℝ) : Row := rowRule x [-2,-2,-2,-1,-1] 1 (node68 x) ![(scale (node1 x) (node70 x)), (scale (node19 x) (node27 x)), (scale (node25 x) (node23 x)), (scale (node0 x) (node71 x))]
private theorem sound85 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node85 n)) := by
  calc
    P [-2,-1,-2,-1,-1] = _ := (congrArg P (by decide : [-2,-1,-2,-1,-1] = bump [-2,-2,-2,-1,-1] 1)).trans (H.raise [-2,-2,-2,-1,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node85, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-1,-1] 1)
      · exact (sound68 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-1,-1] 0) * P (right [-2,-2,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node70 n))
          rw [show left [-2,-2,-2,-1,-1] 0=[-1] by decide,show right [-2,-2,-2,-1,-1] 0=[-1,-2,-1,-1] by decide]
          rw [sound1 hn H, sound70 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1,-1] 1) * P (right [-2,-2,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node27 n))
          rw [show left [-2,-2,-2,-1,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-1,-1] 1=[-1,-1,-1] by decide]
          rw [sound19 hn H, sound27 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1,-1] 2) * P (right [-2,-2,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node23 n))
          rw [show left [-2,-2,-2,-1,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-1,-1] 2=[0,-1] by decide]
          rw [sound23 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-2,-2,-2,-1,-1] 3) * P (right [-2,-2,-2,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node71 n))
          rw [show left [-2,-2,-2,-1,-1] 3=[-2,-2,-2,0] by decide,show right [-2,-2,-2,-1,-1] 3=[0] by decide]
          rw [sound71 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node86 (x : ℝ) : Row := (node52 x)
private theorem sound86 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node86 n)) := by
  exact (H.reverse [0,-2,-1,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound52 hn H)

noncomputable def node87 (x : ℝ) : Row := rowRule x [-2,-1,-2,-1] 3 (embed 0) ![(scale (node1 x) (node51 x)), (embed ((node26 x) * (node2 x))), (scale (node0 x) (node24 x))]
private theorem sound87 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-1,-2,0] = (eval (P threeBase) (P fiveBase) (node87 n)) := by
  calc
    P [-2,-1,-2,0] = _ := (congrArg P (by decide : [-2,-1,-2,0] = bump [-2,-1,-2,-1] 3)).trans (H.raise [-2,-1,-2,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node87, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-2,-1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-1,-2,-1] 0) * P (right [-2,-1,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node51 n))
          rw [show left [-2,-1,-2,-1] 0=[-1] by decide,show right [-2,-1,-2,-1] 0=[0,-2,-1] by decide]
          rw [sound1 hn H, sound51 hn H, eval_scale]
        · change P (left [-2,-1,-2,-1] 1) * P (right [-2,-1,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node26 n) * (node2 n)))
          rw [show left [-2,-1,-2,-1] 1=[-2,0] by decide,show right [-2,-1,-2,-1] 1=[-1,-1] by decide]
          rw [sound26 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-1,-2,-1] 2) * P (right [-2,-1,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node24 n))
          rw [show left [-2,-1,-2,-1] 2=[-2,-1,-1] by decide,show right [-2,-1,-2,-1] 2=[0] by decide]
          rw [sound24 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node88 (x : ℝ) : Row := rowRule x [-2,-1,-2,-1,-1] 0 (node85 x) ![(scale (node1 x) (node86 x)), (scale (node26 x) (node27 x)), (scale (node25 x) (node24 x)), (scale (node0 x) (node87 x))]
private theorem sound88 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node88 n)) := by
  calc
    P [-1,-1,-2,-1,-1] = _ := (congrArg P (by decide : [-1,-1,-2,-1,-1] = bump [-2,-1,-2,-1,-1] 0)).trans (H.raise [-2,-1,-2,-1,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node88, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-1,-2,-1,-1] 0)
      · exact (sound85 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-1,-2,-1,-1] 0) * P (right [-2,-1,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node86 n))
          rw [show left [-2,-1,-2,-1,-1] 0=[-1] by decide,show right [-2,-1,-2,-1,-1] 0=[0,-2,-1,-1] by decide]
          rw [sound1 hn H, sound86 hn H, eval_scale]
        · change P (left [-2,-1,-2,-1,-1] 1) * P (right [-2,-1,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node26 n) (node27 n))
          rw [show left [-2,-1,-2,-1,-1] 1=[-2,0] by decide,show right [-2,-1,-2,-1,-1] 1=[-1,-1,-1] by decide]
          rw [sound26 hn H, sound27 hn H, eval_scale]
        · change P (left [-2,-1,-2,-1,-1] 2) * P (right [-2,-1,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node24 n))
          rw [show left [-2,-1,-2,-1,-1] 2=[-2,-1,-1] by decide,show right [-2,-1,-2,-1,-1] 2=[0,-1] by decide]
          rw [sound24 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-2,-1,-2,-1,-1] 3) * P (right [-2,-1,-2,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node87 n))
          rw [show left [-2,-1,-2,-1,-1] 3=[-2,-1,-2,0] by decide,show right [-2,-1,-2,-1,-1] 3=[0] by decide]
          rw [sound87 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node89 (x : ℝ) : Row := rowRule x [-1,-1,-2,-1,-1] 4 (node88 x) ![(scale (node0 x) (node86 x)), (scale (node3 x) (node27 x)), (scale (node25 x) (node27 x)), (scale (node0 x) (node52 x))]
private theorem sound89 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-2,-1,0] = (eval (P threeBase) (P fiveBase) (node89 n)) := by
  calc
    P [-1,-1,-2,-1,0] = _ := (congrArg P (by decide : [-1,-1,-2,-1,0] = bump [-1,-1,-2,-1,-1] 4)).trans (H.raise [-1,-1,-2,-1,-1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node89, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,-1,-1] 4)
      · exact (sound88 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,-1,-1] 0) * P (right [-1,-1,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node86 n))
          rw [show left [-1,-1,-2,-1,-1] 0=[0] by decide,show right [-1,-1,-2,-1,-1] 0=[0,-2,-1,-1] by decide]
          rw [sound0 hn H, sound86 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,-1] 1) * P (right [-1,-1,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node27 n))
          rw [show left [-1,-1,-2,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-2,-1,-1] 1=[-1,-1,-1] by decide]
          rw [sound3 hn H, sound27 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,-1] 2) * P (right [-1,-1,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node27 n))
          rw [show left [-1,-1,-2,-1,-1] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,-1,-1] 2=[0,-1] by decide]
          rw [sound27 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-1,-1,-2,-1,-1] 3) * P (right [-1,-1,-2,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node52 n))
          rw [show left [-1,-1,-2,-1,-1] 3=[-1,-1,-2,0] by decide,show right [-1,-1,-2,-1,-1] 3=[0] by decide]
          rw [sound52 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node90 (x : ℝ) : Row := rowRule x [-1,-1,-2,-1,0] 1 (node89 x) ![(scale (node0 x) (node59 x)), (scale (node3 x) (node28 x)), (scale (node34 x) (node27 x)), (scale (node32 x) (node52 x))]
private theorem sound90 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-2,-1,0] = (eval (P threeBase) (P fiveBase) (node90 n)) := by
  calc
    P [-1,0,-2,-1,0] = _ := (congrArg P (by decide : [-1,0,-2,-1,0] = bump [-1,-1,-2,-1,0] 1)).trans (H.raise [-1,-1,-2,-1,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node90, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,-1,0] 1)
      · exact (sound89 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,-1,0] 0) * P (right [-1,-1,-2,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node59 n))
          rw [show left [-1,-1,-2,-1,0] 0=[0] by decide,show right [-1,-1,-2,-1,0] 0=[0,-2,-1,0] by decide]
          rw [sound0 hn H, sound59 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,0] 1) * P (right [-1,-1,-2,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node28 n))
          rw [show left [-1,-1,-2,-1,0] 1=[-1,0] by decide,show right [-1,-1,-2,-1,0] 1=[-1,-1,0] by decide]
          rw [sound3 hn H, sound28 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,0] 2) * P (right [-1,-1,-2,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node27 n))
          rw [show left [-1,-1,-2,-1,0] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,-1,0] 2=[0,0] by decide]
          rw [sound27 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [-1,-1,-2,-1,0] 3) * P (right [-1,-1,-2,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node52 n))
          rw [show left [-1,-1,-2,-1,0] 3=[-1,-1,-2,0] by decide,show right [-1,-1,-2,-1,0] 3=[1] by decide]
          rw [sound52 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node91 (x : ℝ) : Row := rowRule x [-1,-1,-2,-1,-1] 3 (node88 x) ![(scale (node0 x) (node86 x)), (scale (node3 x) (node27 x)), (scale (node25 x) (node27 x)), (scale (node0 x) (node52 x))]
private theorem sound91 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-2,0,-1] = (eval (P threeBase) (P fiveBase) (node91 n)) := by
  calc
    P [-1,-1,-2,0,-1] = _ := (congrArg P (by decide : [-1,-1,-2,0,-1] = bump [-1,-1,-2,-1,-1] 3)).trans (H.raise [-1,-1,-2,-1,-1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node91, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,-1,-1] 3)
      · exact (sound88 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,-1,-1] 0) * P (right [-1,-1,-2,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node86 n))
          rw [show left [-1,-1,-2,-1,-1] 0=[0] by decide,show right [-1,-1,-2,-1,-1] 0=[0,-2,-1,-1] by decide]
          rw [sound0 hn H, sound86 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,-1] 1) * P (right [-1,-1,-2,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node27 n))
          rw [show left [-1,-1,-2,-1,-1] 1=[-1,0] by decide,show right [-1,-1,-2,-1,-1] 1=[-1,-1,-1] by decide]
          rw [sound3 hn H, sound27 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,-1] 2) * P (right [-1,-1,-2,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node27 n))
          rw [show left [-1,-1,-2,-1,-1] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,-1,-1] 2=[0,-1] by decide]
          rw [sound27 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-1,-1,-2,-1,-1] 3) * P (right [-1,-1,-2,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node52 n))
          rw [show left [-1,-1,-2,-1,-1] 3=[-1,-1,-2,0] by decide,show right [-1,-1,-2,-1,-1] 3=[0] by decide]
          rw [sound52 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node92 (x : ℝ) : Row := (node58 x)
private theorem sound92 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,0,-1] = (eval (P threeBase) (P fiveBase) (node92 n)) := by
  exact (H.reverse [0,-2,0,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound58 hn H)

noncomputable def node93 (x : ℝ) : ℝ := (node38 x)
private theorem sound93 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1] = (node93 n) := by
  exact (H.reverse [1,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound38 hn H)

noncomputable def node94 (x : ℝ) : Row := rowRule x [-1,-1,-2,0] 3 (embed 0) ![(scale (node0 x) (node33 x)), (embed ((node3 x) * (node3 x))), (scale (node32 x) (node27 x))]
private theorem sound94 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-2,1] = (eval (P threeBase) (P fiveBase) (node94 n)) := by
  calc
    P [-1,-1,-2,1] = _ := (congrArg P (by decide : [-1,-1,-2,1] = bump [-1,-1,-2,0] 3)).trans (H.raise [-1,-1,-2,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node94, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,0] 0) * P (right [-1,-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node33 n))
          rw [show left [-1,-1,-2,0] 0=[0] by decide,show right [-1,-1,-2,0] 0=[0,-2,0] by decide]
          rw [sound0 hn H, sound33 hn H, eval_scale]
        · change P (left [-1,-1,-2,0] 1) * P (right [-1,-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node3 n)))
          rw [show left [-1,-1,-2,0] 1=[-1,0] by decide,show right [-1,-1,-2,0] 1=[-1,0] by decide]
          rw [sound3 hn H, eval_embed]
        · change P (left [-1,-1,-2,0] 2) * P (right [-1,-1,-2,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node27 n))
          rw [show left [-1,-1,-2,0] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,0] 2=[1] by decide]
          rw [sound27 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node95 (x : ℝ) : Row := rowRule x [-1,-1,-2,0,-1] 1 (node91 x) ![(scale (node0 x) (node92 x)), (scale (node3 x) (node29 x)), (scale (node93 x) (node27 x)), (scale (node0 x) (node94 x))]
private theorem sound95 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-2,0,-1] = (eval (P threeBase) (P fiveBase) (node95 n)) := by
  calc
    P [-1,0,-2,0,-1] = _ := (congrArg P (by decide : [-1,0,-2,0,-1] = bump [-1,-1,-2,0,-1] 1)).trans (H.raise [-1,-1,-2,0,-1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node95, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,0,-1] 1)
      · exact (sound91 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,0,-1] 0) * P (right [-1,-1,-2,0,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node92 n))
          rw [show left [-1,-1,-2,0,-1] 0=[0] by decide,show right [-1,-1,-2,0,-1] 0=[0,-2,0,-1] by decide]
          rw [sound0 hn H, sound92 hn H, eval_scale]
        · change P (left [-1,-1,-2,0,-1] 1) * P (right [-1,-1,-2,0,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node29 n))
          rw [show left [-1,-1,-2,0,-1] 1=[-1,0] by decide,show right [-1,-1,-2,0,-1] 1=[-1,0,-1] by decide]
          rw [sound3 hn H, sound29 hn H, eval_scale]
        · change P (left [-1,-1,-2,0,-1] 2) * P (right [-1,-1,-2,0,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node93 n) (node27 n))
          rw [show left [-1,-1,-2,0,-1] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,0,-1] 2=[1,-1] by decide]
          rw [sound27 hn H, sound93 hn H, eval_scale]; ring
        · change P (left [-1,-1,-2,0,-1] 3) * P (right [-1,-1,-2,0,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node94 n))
          rw [show left [-1,-1,-2,0,-1] 3=[-1,-1,-2,1] by decide,show right [-1,-1,-2,0,-1] 3=[0] by decide]
          rw [sound94 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node96 (x : ℝ) : Row := rowRule x [-1,-1,-1,-2,0] 1 (node81 x) ![(scale (node0 x) (node82 x)), (scale (node3 x) (node33 x)), (scale (node3 x) (node28 x)), (scale (node32 x) (node53 x))]
private theorem sound96 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-1,-2,0] = (eval (P threeBase) (P fiveBase) (node96 n)) := by
  calc
    P [-1,0,-1,-2,0] = _ := (congrArg P (by decide : [-1,0,-1,-2,0] = bump [-1,-1,-1,-2,0] 1)).trans (H.raise [-1,-1,-1,-2,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node96, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-2,0] 1)
      · exact (sound81 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-2,0] 0) * P (right [-1,-1,-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node82 n))
          rw [show left [-1,-1,-1,-2,0] 0=[0] by decide,show right [-1,-1,-1,-2,0] 0=[0,-1,-2,0] by decide]
          rw [sound0 hn H, sound82 hn H, eval_scale]
        · change P (left [-1,-1,-1,-2,0] 1) * P (right [-1,-1,-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node33 n))
          rw [show left [-1,-1,-1,-2,0] 1=[-1,0] by decide,show right [-1,-1,-1,-2,0] 1=[0,-2,0] by decide]
          rw [sound3 hn H, sound33 hn H, eval_scale]
        · change P (left [-1,-1,-1,-2,0] 2) * P (right [-1,-1,-1,-2,0] 2) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node28 n))
          rw [show left [-1,-1,-1,-2,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-2,0] 2=[-1,0] by decide]
          rw [sound28 hn H, sound3 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-2,0] 3) * P (right [-1,-1,-1,-2,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node53 n))
          rw [show left [-1,-1,-1,-2,0] 3=[-1,-1,-1,-1] by decide,show right [-1,-1,-1,-2,0] 3=[1] by decide]
          rw [sound53 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node97 (x : ℝ) : Row := rowRule x [-1,-2,-1,-1,-1] 4 (node79 x) ![(scale (node0 x) (node53 x)), (scale (node2 x) (node46 x)), (scale (node25 x) (node31 x)), (scale (node0 x) (node60 x))]
private theorem sound97 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1,-1,0] = (eval (P threeBase) (P fiveBase) (node97 n)) := by
  calc
    P [-1,-2,-1,-1,0] = _ := (congrArg P (by decide : [-1,-2,-1,-1,0] = bump [-1,-2,-1,-1,-1] 4)).trans (H.raise [-1,-2,-1,-1,-1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node97, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,-1,-1] 4)
      · exact (sound79 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,-1,-1] 0) * P (right [-1,-2,-1,-1,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node53 n))
          rw [show left [-1,-2,-1,-1,-1] 0=[0] by decide,show right [-1,-2,-1,-1,-1] 0=[-1,-1,-1,-1] by decide]
          rw [sound0 hn H, sound53 hn H, eval_scale]
        · change P (left [-1,-2,-1,-1,-1] 1) * P (right [-1,-2,-1,-1,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node46 n))
          rw [show left [-1,-2,-1,-1,-1] 1=[-1,-1] by decide,show right [-1,-2,-1,-1,-1] 1=[0,-1,-1] by decide]
          rw [sound2 hn H, sound46 hn H, eval_scale]
        · change P (left [-1,-2,-1,-1,-1] 2) * P (right [-1,-2,-1,-1,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node25 n) (node31 n))
          rw [show left [-1,-2,-1,-1,-1] 2=[-1,-2,0] by decide,show right [-1,-2,-1,-1,-1] 2=[0,-1] by decide]
          rw [sound31 hn H, sound25 hn H, eval_scale]; ring
        · change P (left [-1,-2,-1,-1,-1] 3) * P (right [-1,-2,-1,-1,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node60 n))
          rw [show left [-1,-2,-1,-1,-1] 3=[-1,-2,-1,0] by decide,show right [-1,-2,-1,-1,-1] 3=[0] by decide]
          rw [sound60 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node98 (x : ℝ) : Row := rowRule x [-1,-2,-1,-1,0] 0 (node97 x) ![(scale (node0 x) (node54 x)), (scale (node2 x) (node42 x)), (scale (node34 x) (node31 x)), (scale (node32 x) (node60 x))]
private theorem sound98 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,-1,-1,0] = (eval (P threeBase) (P fiveBase) (node98 n)) := by
  calc
    P [0,-2,-1,-1,0] = _ := (congrArg P (by decide : [0,-2,-1,-1,0] = bump [-1,-2,-1,-1,0] 0)).trans (H.raise [-1,-2,-1,-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node98, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,-1,0] 0)
      · exact (sound97 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,-1,0] 0) * P (right [-1,-2,-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node54 n))
          rw [show left [-1,-2,-1,-1,0] 0=[0] by decide,show right [-1,-2,-1,-1,0] 0=[-1,-1,-1,0] by decide]
          rw [sound0 hn H, sound54 hn H, eval_scale]
        · change P (left [-1,-2,-1,-1,0] 1) * P (right [-1,-2,-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node42 n))
          rw [show left [-1,-2,-1,-1,0] 1=[-1,-1] by decide,show right [-1,-2,-1,-1,0] 1=[0,-1,0] by decide]
          rw [sound2 hn H, sound42 hn H, eval_scale]
        · change P (left [-1,-2,-1,-1,0] 2) * P (right [-1,-2,-1,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node31 n))
          rw [show left [-1,-2,-1,-1,0] 2=[-1,-2,0] by decide,show right [-1,-2,-1,-1,0] 2=[0,0] by decide]
          rw [sound31 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [-1,-2,-1,-1,0] 3) * P (right [-1,-2,-1,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node60 n))
          rw [show left [-1,-2,-1,-1,0] 3=[-1,-2,-1,0] by decide,show right [-1,-2,-1,-1,0] 3=[1] by decide]
          rw [sound60 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node99 (x : ℝ) : Row := rowRule x [-2,-2,-2,-2,-1] 2 (node66 x) ![(scale (node1 x) (node67 x)), (scale (node19 x) (node30 x)), (scale (node2 x) (node23 x)), (scale (node0 x) (node64 x))]
private theorem sound99 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-1,-2,-1] = (eval (P threeBase) (P fiveBase) (node99 n)) := by
  calc
    P [-2,-2,-1,-2,-1] = _ := (congrArg P (by decide : [-2,-2,-1,-2,-1] = bump [-2,-2,-2,-2,-1] 2)).trans (H.raise [-2,-2,-2,-2,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node99, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-2,-1] 2)
      · exact (sound66 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-2,-1] 0) * P (right [-2,-2,-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node67 n))
          rw [show left [-2,-2,-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-2,-2,-1] 0=[-1,-2,-2,-1] by decide]
          rw [sound1 hn H, sound67 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2,-1] 1) * P (right [-2,-2,-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node30 n))
          rw [show left [-2,-2,-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-2,-1] 1=[-1,-2,-1] by decide]
          rw [sound19 hn H, sound30 hn H, eval_scale]
        · change P (left [-2,-2,-2,-2,-1] 2) * P (right [-2,-2,-2,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node23 n))
          rw [show left [-2,-2,-2,-2,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-2,-1] 2=[-1,-1] by decide]
          rw [sound23 hn H, sound2 hn H, eval_scale]; ring
        · change P (left [-2,-2,-2,-2,-1] 3) * P (right [-2,-2,-2,-2,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node64 n))
          rw [show left [-2,-2,-2,-2,-1] 3=[-2,-2,-2,-1] by decide,show right [-2,-2,-2,-2,-1] 3=[0] by decide]
          rw [sound64 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node100 (x : ℝ) : Row := (node70 x)
private theorem sound100 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-2,-1] = (eval (P threeBase) (P fiveBase) (node100 n)) := by
  exact (H.reverse [-1,-1,-2,-1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound70 hn H)

noncomputable def node101 (x : ℝ) : Row := rowRule x [-2,-2,-2,-1] 2 (embed 0) ![(scale (node1 x) (node30 x)), (embed ((node19 x) * (node2 x))), (scale (node0 x) (node23 x))]
private theorem sound101 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-2,-2,-1,-1] = (eval (P threeBase) (P fiveBase) (node101 n)) := by
  calc
    P [-2,-2,-1,-1] = _ := (congrArg P (by decide : [-2,-2,-1,-1] = bump [-2,-2,-2,-1] 2)).trans (H.raise [-2,-2,-2,-1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node101, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-2,-1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-2,-2,-2,-1] 0) * P (right [-2,-2,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node30 n))
          rw [show left [-2,-2,-2,-1] 0=[-1] by decide,show right [-2,-2,-2,-1] 0=[-1,-2,-1] by decide]
          rw [sound1 hn H, sound30 hn H, eval_scale]
        · change P (left [-2,-2,-2,-1] 1) * P (right [-2,-2,-2,-1] 1) = eval (P threeBase) (P fiveBase) (embed ((node19 n) * (node2 n)))
          rw [show left [-2,-2,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-2,-1] 1=[-1,-1] by decide]
          rw [sound19 hn H, sound2 hn H, eval_embed]
        · change P (left [-2,-2,-2,-1] 2) * P (right [-2,-2,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node23 n))
          rw [show left [-2,-2,-2,-1] 2=[-2,-2,-1] by decide,show right [-2,-2,-2,-1] 2=[0] by decide]
          rw [sound23 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node102 (x : ℝ) : Row := rowRule x [-2,-2,-1,-2,-1] 0 (node99 x) ![(scale (node1 x) (node100 x)), (scale (node19 x) (node51 x)), (scale (node2 x) (node69 x)), (scale (node0 x) (node101 x))]
private theorem sound102 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1,-2,-1] = (eval (P threeBase) (P fiveBase) (node102 n)) := by
  calc
    P [-1,-2,-1,-2,-1] = _ := (congrArg P (by decide : [-1,-2,-1,-2,-1] = bump [-2,-2,-1,-2,-1] 0)).trans (H.raise [-2,-2,-1,-2,-1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node102, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-2,-2,-1,-2,-1] 0)
      · exact (sound99 hn H)
      · funext j
        fin_cases j
        · change P (left [-2,-2,-1,-2,-1] 0) * P (right [-2,-2,-1,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node1 n) (node100 n))
          rw [show left [-2,-2,-1,-2,-1] 0=[-1] by decide,show right [-2,-2,-1,-2,-1] 0=[-1,-1,-2,-1] by decide]
          rw [sound1 hn H, sound100 hn H, eval_scale]
        · change P (left [-2,-2,-1,-2,-1] 1) * P (right [-2,-2,-1,-2,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node19 n) (node51 n))
          rw [show left [-2,-2,-1,-2,-1] 1=[-2,-1] by decide,show right [-2,-2,-1,-2,-1] 1=[0,-2,-1] by decide]
          rw [sound19 hn H, sound51 hn H, eval_scale]
        · change P (left [-2,-2,-1,-2,-1] 2) * P (right [-2,-2,-1,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node69 n))
          rw [show left [-2,-2,-1,-2,-1] 2=[-2,-2,0] by decide,show right [-2,-2,-1,-2,-1] 2=[-1,-1] by decide]
          rw [sound69 hn H, sound2 hn H, eval_scale]; ring
        · change P (left [-2,-2,-1,-2,-1] 3) * P (right [-2,-2,-1,-2,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node101 n))
          rw [show left [-2,-2,-1,-2,-1] 3=[-2,-2,-1,-1] by decide,show right [-2,-2,-1,-2,-1] 3=[0] by decide]
          rw [sound101 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node103 (x : ℝ) : Row := rowRule x [-1,-2,-1,-2,-1] 4 (node102 x) ![(scale (node0 x) (node100 x)), (scale (node2 x) (node51 x)), (scale (node2 x) (node31 x)), (scale (node0 x) (node70 x))]
private theorem sound103 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,-1,-2,0] = (eval (P threeBase) (P fiveBase) (node103 n)) := by
  calc
    P [-1,-2,-1,-2,0] = _ := (congrArg P (by decide : [-1,-2,-1,-2,0] = bump [-1,-2,-1,-2,-1] 4)).trans (H.raise [-1,-2,-1,-2,-1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node103, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,-2,-1] 4)
      · exact (sound102 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,-2,-1] 0) * P (right [-1,-2,-1,-2,-1] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node100 n))
          rw [show left [-1,-2,-1,-2,-1] 0=[0] by decide,show right [-1,-2,-1,-2,-1] 0=[-1,-1,-2,-1] by decide]
          rw [sound0 hn H, sound100 hn H, eval_scale]
        · change P (left [-1,-2,-1,-2,-1] 1) * P (right [-1,-2,-1,-2,-1] 1) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node51 n))
          rw [show left [-1,-2,-1,-2,-1] 1=[-1,-1] by decide,show right [-1,-2,-1,-2,-1] 1=[0,-2,-1] by decide]
          rw [sound2 hn H, sound51 hn H, eval_scale]
        · change P (left [-1,-2,-1,-2,-1] 2) * P (right [-1,-2,-1,-2,-1] 2) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node31 n))
          rw [show left [-1,-2,-1,-2,-1] 2=[-1,-2,0] by decide,show right [-1,-2,-1,-2,-1] 2=[-1,-1] by decide]
          rw [sound31 hn H, sound2 hn H, eval_scale]; ring
        · change P (left [-1,-2,-1,-2,-1] 3) * P (right [-1,-2,-1,-2,-1] 3) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node70 n))
          rw [show left [-1,-2,-1,-2,-1] 3=[-1,-2,-1,-1] by decide,show right [-1,-2,-1,-2,-1] 3=[0] by decide]
          rw [sound70 hn H, sound0 hn H, eval_scale]; ring

noncomputable def node104 (x : ℝ) : Row := rowRule x [-1,-2,-1,-2,0] 2 (node103 x) ![(scale (node0 x) (node52 x)), (scale (node2 x) (node33 x)), (scale (node3 x) (node31 x)), (scale (node32 x) (node70 x))]
private theorem sound104 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,0,-2,0] = (eval (P threeBase) (P fiveBase) (node104 n)) := by
  calc
    P [-1,-2,0,-2,0] = _ := (congrArg P (by decide : [-1,-2,0,-2,0] = bump [-1,-2,-1,-2,0] 2)).trans (H.raise [-1,-2,-1,-2,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node104, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,-1,-2,0] 2)
      · exact (sound103 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,-1,-2,0] 0) * P (right [-1,-2,-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node52 n))
          rw [show left [-1,-2,-1,-2,0] 0=[0] by decide,show right [-1,-2,-1,-2,0] 0=[-1,-1,-2,0] by decide]
          rw [sound0 hn H, sound52 hn H, eval_scale]
        · change P (left [-1,-2,-1,-2,0] 1) * P (right [-1,-2,-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node33 n))
          rw [show left [-1,-2,-1,-2,0] 1=[-1,-1] by decide,show right [-1,-2,-1,-2,0] 1=[0,-2,0] by decide]
          rw [sound2 hn H, sound33 hn H, eval_scale]
        · change P (left [-1,-2,-1,-2,0] 2) * P (right [-1,-2,-1,-2,0] 2) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node31 n))
          rw [show left [-1,-2,-1,-2,0] 2=[-1,-2,0] by decide,show right [-1,-2,-1,-2,0] 2=[-1,0] by decide]
          rw [sound31 hn H, sound3 hn H, eval_scale]; ring
        · change P (left [-1,-2,-1,-2,0] 3) * P (right [-1,-2,-1,-2,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node70 n))
          rw [show left [-1,-2,-1,-2,0] 3=[-1,-2,-1,-1] by decide,show right [-1,-2,-1,-2,0] 3=[1] by decide]
          rw [sound70 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node105 (x : ℝ) : Row := rowRule x [0,-2,0] 2 (node33 x) ![(embed ((node32 x) * (node3 x))), (embed ((node25 x) * (node32 x)))]
private theorem sound105 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,1] = (eval (P threeBase) (P fiveBase) (node105 n)) := by
  calc
    P [0,-2,1] = _ := (congrArg P (by decide : [0,-2,1] = bump [0,-2,0] 2)).trans (H.raise [0,-2,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node105, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-2,0] 2)
      · exact (sound33 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-2,0] 0) * P (right [0,-2,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node3 n)))
          rw [show left [0,-2,0] 0=[1] by decide,show right [0,-2,0] 0=[-1,0] by decide]
          rw [sound32 hn H, sound3 hn H, eval_embed]
        · change P (left [0,-2,0] 1) * P (right [0,-2,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node25 n) * (node32 n)))
          rw [show left [0,-2,0] 1=[0,-1] by decide,show right [0,-2,0] 1=[1] by decide]
          rw [sound25 hn H, sound32 hn H, eval_embed]

noncomputable def node106 (x : ℝ) : Row := (node105 x)
private theorem sound106 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-2,0] = (eval (P threeBase) (P fiveBase) (node106 n)) := by
  exact (H.reverse [1,-2,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound105 hn H)

noncomputable def node107 (x : ℝ) : Row := rowRule x [-1,-2,0] 2 (node31 x) ![(embed ((node0 x) * (node3 x))), (embed ((node2 x) * (node32 x)))]
private theorem sound107 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-2,1] = (eval (P threeBase) (P fiveBase) (node107 n)) := by
  calc
    P [-1,-2,1] = _ := (congrArg P (by decide : [-1,-2,1] = bump [-1,-2,0] 2)).trans (H.raise [-1,-2,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node107, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,0] 2)
      · exact (sound31 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,0] 0) * P (right [-1,-2,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node3 n)))
          rw [show left [-1,-2,0] 0=[0] by decide,show right [-1,-2,0] 0=[-1,0] by decide]
          rw [sound0 hn H, sound3 hn H, eval_embed]
        · change P (left [-1,-2,0] 1) * P (right [-1,-2,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node2 n) * (node32 n)))
          rw [show left [-1,-2,0] 1=[-1,-1] by decide,show right [-1,-2,0] 1=[1] by decide]
          rw [sound2 hn H, sound32 hn H, eval_embed]

noncomputable def node108 (x : ℝ) : Row := rowRule x [-1,-2,0,-2,0] 0 (node104 x) ![(scale (node0 x) (node58 x)), (scale (node2 x) (node106 x)), (scale (node3 x) (node107 x)), (scale (node32 x) (node56 x))]
private theorem sound108 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-2,0,-2,0] = (eval (P threeBase) (P fiveBase) (node108 n)) := by
  calc
    P [0,-2,0,-2,0] = _ := (congrArg P (by decide : [0,-2,0,-2,0] = bump [-1,-2,0,-2,0] 0)).trans (H.raise [-1,-2,0,-2,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node108, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-2,0,-2,0] 0)
      · exact (sound104 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-2,0,-2,0] 0) * P (right [-1,-2,0,-2,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node58 n))
          rw [show left [-1,-2,0,-2,0] 0=[0] by decide,show right [-1,-2,0,-2,0] 0=[-1,0,-2,0] by decide]
          rw [sound0 hn H, sound58 hn H, eval_scale]
        · change P (left [-1,-2,0,-2,0] 1) * P (right [-1,-2,0,-2,0] 1) = eval (P threeBase) (P fiveBase) (scale (node2 n) (node106 n))
          rw [show left [-1,-2,0,-2,0] 1=[-1,-1] by decide,show right [-1,-2,0,-2,0] 1=[1,-2,0] by decide]
          rw [sound2 hn H, sound106 hn H, eval_scale]
        · change P (left [-1,-2,0,-2,0] 2) * P (right [-1,-2,0,-2,0] 2) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node107 n))
          rw [show left [-1,-2,0,-2,0] 2=[-1,-2,1] by decide,show right [-1,-2,0,-2,0] 2=[-1,0] by decide]
          rw [sound107 hn H, sound3 hn H, eval_scale]; ring
        · change P (left [-1,-2,0,-2,0] 3) * P (right [-1,-2,0,-2,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node56 n))
          rw [show left [-1,-2,0,-2,0] 3=[-1,-2,0,-1] by decide,show right [-1,-2,0,-2,0] 3=[1] by decide]
          rw [sound56 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node109 (x : ℝ) : Row := rowRule x [-1,-1,-2,-1,0] 0 (node89 x) ![(scale (node0 x) (node59 x)), (scale (node3 x) (node28 x)), (scale (node34 x) (node27 x)), (scale (node32 x) (node52 x))]
private theorem sound109 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,-2,-1,0] = (eval (P threeBase) (P fiveBase) (node109 n)) := by
  calc
    P [0,-1,-2,-1,0] = _ := (congrArg P (by decide : [0,-1,-2,-1,0] = bump [-1,-1,-2,-1,0] 0)).trans (H.raise [-1,-1,-2,-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node109, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-2,-1,0] 0)
      · exact (sound89 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-2,-1,0] 0) * P (right [-1,-1,-2,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node59 n))
          rw [show left [-1,-1,-2,-1,0] 0=[0] by decide,show right [-1,-1,-2,-1,0] 0=[0,-2,-1,0] by decide]
          rw [sound0 hn H, sound59 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,0] 1) * P (right [-1,-1,-2,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node28 n))
          rw [show left [-1,-1,-2,-1,0] 1=[-1,0] by decide,show right [-1,-1,-2,-1,0] 1=[-1,-1,0] by decide]
          rw [sound3 hn H, sound28 hn H, eval_scale]
        · change P (left [-1,-1,-2,-1,0] 2) * P (right [-1,-1,-2,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node27 n))
          rw [show left [-1,-1,-2,-1,0] 2=[-1,-1,-1] by decide,show right [-1,-1,-2,-1,0] 2=[0,0] by decide]
          rw [sound27 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [-1,-1,-2,-1,0] 3) * P (right [-1,-1,-2,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node52 n))
          rw [show left [-1,-1,-2,-1,0] 3=[-1,-1,-2,0] by decide,show right [-1,-1,-2,-1,0] 3=[1] by decide]
          rw [sound52 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node110 (x : ℝ) : Row := (node40 x)
private theorem sound110 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,0] = (eval (P threeBase) (P fiveBase) (node110 n)) := by
  exact (H.reverse [1,0,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound40 hn H)

noncomputable def node111 (x : ℝ) : Row := rowRule x [-1,0,0] 2 (node36 x) ![(embed ((node0 x) * (node37 x))), (embed ((node38 x) * (node32 x)))]
private theorem sound111 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,1] = (eval (P threeBase) (P fiveBase) (node111 n)) := by
  calc
    P [-1,0,1] = _ := (congrArg P (by decide : [-1,0,1] = bump [-1,0,0] 2)).trans (H.raise [-1,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node111, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0] 2)
      · exact (sound36 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,0,0] 0) * P (right [-1,0,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node37 n)))
          rw [show left [-1,0,0] 0=[0] by decide,show right [-1,0,0] 0=[1,0] by decide]
          rw [sound0 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,0,0] 1) * P (right [-1,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node32 n)))
          rw [show left [-1,0,0] 1=[-1,1] by decide,show right [-1,0,0] 1=[1] by decide]
          rw [sound38 hn H, sound32 hn H, eval_embed]

noncomputable def node112 (x : ℝ) : Row := rowRule x [-1,0,0,0] 3 (embed 0) ![(scale (node0 x) (node110 x)), (embed ((node38 x) * (node37 x))), (scale (node32 x) (node111 x))]
private theorem sound112 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,0,1] = (eval (P threeBase) (P fiveBase) (node112 n)) := by
  calc
    P [-1,0,0,1] = _ := (congrArg P (by decide : [-1,0,0,1] = bump [-1,0,0,0] 3)).trans (H.raise [-1,0,0,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node112, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,0,0,0] 0) * P (right [-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node110 n))
          rw [show left [-1,0,0,0] 0=[0] by decide,show right [-1,0,0,0] 0=[1,0,0] by decide]
          rw [sound0 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,0,0,0] 1) * P (right [-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node37 n)))
          rw [show left [-1,0,0,0] 1=[-1,1] by decide,show right [-1,0,0,0] 1=[1,0] by decide]
          rw [sound38 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,0,0,0] 2) * P (right [-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node111 n))
          rw [show left [-1,0,0,0] 2=[-1,0,1] by decide,show right [-1,0,0,0] 2=[1] by decide]
          rw [sound111 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node113 (x : ℝ) : Row := rowRule x [-1,0,0,0] 2 (embed 0) ![(scale (node0 x) (node110 x)), (embed ((node38 x) * (node37 x))), (scale (node32 x) (node111 x))]
private theorem sound113 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,1,0] = (eval (P threeBase) (P fiveBase) (node113 n)) := by
  calc
    P [-1,0,1,0] = _ := (congrArg P (by decide : [-1,0,1,0] = bump [-1,0,0,0] 2)).trans (H.raise [-1,0,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node113, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0,0] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,0,0,0] 0) * P (right [-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node110 n))
          rw [show left [-1,0,0,0] 0=[0] by decide,show right [-1,0,0,0] 0=[1,0,0] by decide]
          rw [sound0 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,0,0,0] 1) * P (right [-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node37 n)))
          rw [show left [-1,0,0,0] 1=[-1,1] by decide,show right [-1,0,0,0] 1=[1,0] by decide]
          rw [sound38 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,0,0,0] 2) * P (right [-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node111 n))
          rw [show left [-1,0,0,0] 2=[-1,0,1] by decide,show right [-1,0,0,0] 2=[1] by decide]
          rw [sound111 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node114 (x : ℝ) : Row := rowRule x [-1,0,0,0] 1 (embed 0) ![(scale (node0 x) (node110 x)), (embed ((node38 x) * (node37 x))), (scale (node32 x) (node111 x))]
private theorem sound114 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,1,0,0] = (eval (P threeBase) (P fiveBase) (node114 n)) := by
  calc
    P [-1,1,0,0] = _ := (congrArg P (by decide : [-1,1,0,0] = bump [-1,0,0,0] 1)).trans (H.raise [-1,0,0,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node114, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0,0] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,0,0,0] 0) * P (right [-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node110 n))
          rw [show left [-1,0,0,0] 0=[0] by decide,show right [-1,0,0,0] 0=[1,0,0] by decide]
          rw [sound0 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,0,0,0] 1) * P (right [-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node37 n)))
          rw [show left [-1,0,0,0] 1=[-1,1] by decide,show right [-1,0,0,0] 1=[1,0] by decide]
          rw [sound38 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,0,0,0] 2) * P (right [-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node111 n))
          rw [show left [-1,0,0,0] 2=[-1,0,1] by decide,show right [-1,0,0,0] 2=[1] by decide]
          rw [sound111 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node115 (x : ℝ) : Row := (node43 x)
private theorem sound115 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,0] = (eval (P threeBase) (P fiveBase) (node115 n)) := by
  exact (H.reverse [1,-1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound43 hn H)

noncomputable def node116 (x : ℝ) : Row := rowRule x [0,0,-1,0] 3 (embed 0) ![(scale (node32 x) (node115 x)), (embed ((node35 x) * (node34 x))), (scale (node32 x) (node39 x))]
private theorem sound116 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,-1,1] = (eval (P threeBase) (P fiveBase) (node116 n)) := by
  calc
    P [0,0,-1,1] = _ := (congrArg P (by decide : [0,0,-1,1] = bump [0,0,-1,0] 3)).trans (H.raise [0,0,-1,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node116, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,-1,0] 0) * P (right [0,0,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node115 n))
          rw [show left [0,0,-1,0] 0=[1] by decide,show right [0,0,-1,0] 0=[1,-1,0] by decide]
          rw [sound32 hn H, sound115 hn H, eval_scale]
        · change P (left [0,0,-1,0] 1) * P (right [0,0,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node34 n)))
          rw [show left [0,0,-1,0] 1=[0,1] by decide,show right [0,0,-1,0] 1=[0,0] by decide]
          rw [sound35 hn H, sound34 hn H, eval_embed]
        · change P (left [0,0,-1,0] 2) * P (right [0,0,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node39 n))
          rw [show left [0,0,-1,0] 2=[0,0,0] by decide,show right [0,0,-1,0] 2=[1] by decide]
          rw [sound39 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node117 (x : ℝ) : Row := rowRule x [-1,0,0,0] 0 (embed 0) ![(scale (node0 x) (node110 x)), (embed ((node38 x) * (node37 x))), (scale (node32 x) (node111 x))]
private theorem sound117 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,0] = (eval (P threeBase) (P fiveBase) (node117 n)) := by
  calc
    P [0,0,0,0] = _ := (congrArg P (by decide : [0,0,0,0] = bump [-1,0,0,0] 0)).trans (H.raise [-1,0,0,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node117, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0,0] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,0,0,0] 0) * P (right [-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node110 n))
          rw [show left [-1,0,0,0] 0=[0] by decide,show right [-1,0,0,0] 0=[1,0,0] by decide]
          rw [sound0 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,0,0,0] 1) * P (right [-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node37 n)))
          rw [show left [-1,0,0,0] 1=[-1,1] by decide,show right [-1,0,0,0] 1=[1,0] by decide]
          rw [sound38 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,0,0,0] 2) * P (right [-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node111 n))
          rw [show left [-1,0,0,0] 2=[-1,0,1] by decide,show right [-1,0,0,0] 2=[1] by decide]
          rw [sound111 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node118 (x : ℝ) : Row := rowRule x [0,0,0,0] 3 (embed 0) ![(scale (node32 x) (node110 x)), (embed ((node35 x) * (node37 x))), (scale (node32 x) (node40 x))]
private theorem sound118 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,1] = (eval (P threeBase) (P fiveBase) (node118 n)) := by
  calc
    P [0,0,0,1] = _ := (congrArg P (by decide : [0,0,0,1] = bump [0,0,0,0] 3)).trans (H.raise [0,0,0,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node118, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,0,0] 0) * P (right [0,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node110 n))
          rw [show left [0,0,0,0] 0=[1] by decide,show right [0,0,0,0] 0=[1,0,0] by decide]
          rw [sound32 hn H, sound110 hn H, eval_scale]
        · change P (left [0,0,0,0] 1) * P (right [0,0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node37 n)))
          rw [show left [0,0,0,0] 1=[0,1] by decide,show right [0,0,0,0] 1=[1,0] by decide]
          rw [sound35 hn H, sound37 hn H, eval_embed]
        · change P (left [0,0,0,0] 2) * P (right [0,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node40 n))
          rw [show left [0,0,0,0] 2=[0,0,1] by decide,show right [0,0,0,0] 2=[1] by decide]
          rw [sound40 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node119 (x : ℝ) : Row := rowRule x [0,0,0,0] 2 (embed 0) ![(scale (node32 x) (node110 x)), (embed ((node35 x) * (node37 x))), (scale (node32 x) (node40 x))]
private theorem sound119 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,0] = (eval (P threeBase) (P fiveBase) (node119 n)) := by
  calc
    P [0,0,1,0] = _ := (congrArg P (by decide : [0,0,1,0] = bump [0,0,0,0] 2)).trans (H.raise [0,0,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node119, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,0,0] 0) * P (right [0,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node110 n))
          rw [show left [0,0,0,0] 0=[1] by decide,show right [0,0,0,0] 0=[1,0,0] by decide]
          rw [sound32 hn H, sound110 hn H, eval_scale]
        · change P (left [0,0,0,0] 1) * P (right [0,0,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node37 n)))
          rw [show left [0,0,0,0] 1=[0,1] by decide,show right [0,0,0,0] 1=[1,0] by decide]
          rw [sound35 hn H, sound37 hn H, eval_embed]
        · change P (left [0,0,0,0] 2) * P (right [0,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node40 n))
          rw [show left [0,0,0,0] 2=[0,0,1] by decide,show right [0,0,0,0] 2=[1] by decide]
          rw [sound40 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node120 (x : ℝ) : Row := rowRule x [0,-1,0,0] 2 (embed 0) ![(scale (node32 x) (node39 x)), (embed ((node34 x) * (node37 x))), (scale (node32 x) (node43 x))]
private theorem sound120 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,1,0] = (eval (P threeBase) (P fiveBase) (node120 n)) := by
  calc
    P [0,-1,1,0] = _ := (congrArg P (by decide : [0,-1,1,0] = bump [0,-1,0,0] 2)).trans (H.raise [0,-1,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node120, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,0] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,-1,0,0] 0) * P (right [0,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node39 n))
          rw [show left [0,-1,0,0] 0=[1] by decide,show right [0,-1,0,0] 0=[0,0,0] by decide]
          rw [sound32 hn H, sound39 hn H, eval_scale]
        · change P (left [0,-1,0,0] 1) * P (right [0,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node34 n) * (node37 n)))
          rw [show left [0,-1,0,0] 1=[0,0] by decide,show right [0,-1,0,0] 1=[1,0] by decide]
          rw [sound34 hn H, sound37 hn H, eval_embed]
        · change P (left [0,-1,0,0] 2) * P (right [0,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node43 n))
          rw [show left [0,-1,0,0] 2=[0,-1,1] by decide,show right [0,-1,0,0] 2=[1] by decide]
          rw [sound43 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node121 (x : ℝ) : Row := (node120 x)
private theorem sound121 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,-1,0] = (eval (P threeBase) (P fiveBase) (node121 n)) := by
  exact (H.reverse [0,1,-1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound120 hn H)

noncomputable def node122 (x : ℝ) : Row := rowRule x [0,0,-1,1] 1 (embed 0) ![(scale (node32 x) (node45 x)), (embed ((node35 x) * (node35 x))), (scale (node44 x) (node39 x))]
private theorem sound122 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,-1,1] = (eval (P threeBase) (P fiveBase) (node122 n)) := by
  calc
    P [0,1,-1,1] = _ := (congrArg P (by decide : [0,1,-1,1] = bump [0,0,-1,1] 1)).trans (H.raise [0,0,-1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node122, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,1] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,-1,1] 0) * P (right [0,0,-1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node45 n))
          rw [show left [0,0,-1,1] 0=[1] by decide,show right [0,0,-1,1] 0=[1,-1,1] by decide]
          rw [sound32 hn H, sound45 hn H, eval_scale]
        · change P (left [0,0,-1,1] 1) * P (right [0,0,-1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node35 n)))
          rw [show left [0,0,-1,1] 1=[0,1] by decide,show right [0,0,-1,1] 1=[0,1] by decide]
          rw [sound35 hn H, eval_embed]
        · change P (left [0,0,-1,1] 2) * P (right [0,0,-1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node39 n))
          rw [show left [0,0,-1,1] 2=[0,0,0] by decide,show right [0,0,-1,1] 2=[2] by decide]
          rw [sound39 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node123 (x : ℝ) : ℝ := rule x [0,1] 0 0 ![(node32 x) * (node44 x)]
private theorem sound123 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1] = (node123 n) := by
  calc
    P [1,1] = _ := (congrArg P (by decide : [1,1] = bump [0,1] 0)).trans (H.raise [0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node123]
      apply congrArg₂ (rule (n:ℝ) [0,1] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [0,1] 0) * P (right [0,1] 0) = (node32 n) * (node44 n)
          rw [show left [0,1] 0=[1] by decide,show right [0,1] 0=[2] by decide]
          rw [sound32 hn H, sound44 hn H]

noncomputable def node124 (x : ℝ) : Row := rowRule x [0,-1,0,1] 0 (embed 0) ![(scale (node32 x) (node40 x)), (embed ((node34 x) * (node123 x))), (scale (node44 x) (node43 x))]
private theorem sound124 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,0,1] = (eval (P threeBase) (P fiveBase) (node124 n)) := by
  calc
    P [1,-1,0,1] = _ := (congrArg P (by decide : [1,-1,0,1] = bump [0,-1,0,1] 0)).trans (H.raise [0,-1,0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node124, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,-1,0,1] 0) * P (right [0,-1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node40 n))
          rw [show left [0,-1,0,1] 0=[1] by decide,show right [0,-1,0,1] 0=[0,0,1] by decide]
          rw [sound32 hn H, sound40 hn H, eval_scale]
        · change P (left [0,-1,0,1] 1) * P (right [0,-1,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node34 n) * (node123 n)))
          rw [show left [0,-1,0,1] 1=[0,0] by decide,show right [0,-1,0,1] 1=[1,1] by decide]
          rw [sound34 hn H, sound123 hn H, eval_embed]
        · change P (left [0,-1,0,1] 2) * P (right [0,-1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node43 n))
          rw [show left [0,-1,0,1] 2=[0,-1,1] by decide,show right [0,-1,0,1] 2=[2] by decide]
          rw [sound43 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node125 (x : ℝ) : Row := rowRule x [0,-1,0,0] 3 (embed 0) ![(scale (node32 x) (node39 x)), (embed ((node34 x) * (node37 x))), (scale (node32 x) (node43 x))]
private theorem sound125 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0,1] = (eval (P threeBase) (P fiveBase) (node125 n)) := by
  calc
    P [0,-1,0,1] = _ := (congrArg P (by decide : [0,-1,0,1] = bump [0,-1,0,0] 3)).trans (H.raise [0,-1,0,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node125, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,-1,0,0] 0) * P (right [0,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node39 n))
          rw [show left [0,-1,0,0] 0=[1] by decide,show right [0,-1,0,0] 0=[0,0,0] by decide]
          rw [sound32 hn H, sound39 hn H, eval_scale]
        · change P (left [0,-1,0,0] 1) * P (right [0,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node34 n) * (node37 n)))
          rw [show left [0,-1,0,0] 1=[0,0] by decide,show right [0,-1,0,0] 1=[1,0] by decide]
          rw [sound34 hn H, sound37 hn H, eval_embed]
        · change P (left [0,-1,0,0] 2) * P (right [0,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node43 n))
          rw [show left [0,-1,0,0] 2=[0,-1,1] by decide,show right [0,-1,0,0] 2=[1] by decide]
          rw [sound43 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node126 (x : ℝ) : Row := (node125 x)
private theorem sound126 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,-1,0] = (eval (P threeBase) (P fiveBase) (node126 n)) := by
  exact (H.reverse [1,0,-1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound125 hn H)

noncomputable def node127 (x : ℝ) : Row := rowRule x [-1,-1,-1,0] 0 (embed 0) ![(scale (node0 x) (node42 x)), (embed ((node3 x) * (node34 x))), (scale (node32 x) (node28 x))]
private theorem sound127 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,-1,0] = (eval (P threeBase) (P fiveBase) (node127 n)) := by
  calc
    P [0,-1,-1,0] = _ := (congrArg P (by decide : [0,-1,-1,0] = bump [-1,-1,-1,0] 0)).trans (H.raise [-1,-1,-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node127, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,0] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,0] 0) * P (right [-1,-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node42 n))
          rw [show left [-1,-1,-1,0] 0=[0] by decide,show right [-1,-1,-1,0] 0=[0,-1,0] by decide]
          rw [sound0 hn H, sound42 hn H, eval_scale]
        · change P (left [-1,-1,-1,0] 1) * P (right [-1,-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node34 n)))
          rw [show left [-1,-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,-1,0] 1=[0,0] by decide]
          rw [sound3 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-1,-1,0] 2) * P (right [-1,-1,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node28 n))
          rw [show left [-1,-1,-1,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,0] 2=[1] by decide]
          rw [sound28 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node128 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1,0] 3 (node77 x) ![(scale (node0 x) (node127 x)), (scale (node3 x) (node42 x)), (scale (node34 x) (node28 x)), (scale (node32 x) (node54 x))]
private theorem sound128 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,0,0] = (eval (P threeBase) (P fiveBase) (node128 n)) := by
  calc
    P [-1,-1,-1,0,0] = _ := (congrArg P (by decide : [-1,-1,-1,0,0] = bump [-1,-1,-1,-1,0] 3)).trans (H.raise [-1,-1,-1,-1,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node128, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1,0] 3)
      · exact (sound77 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1,0] 0) * P (right [-1,-1,-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node127 n))
          rw [show left [-1,-1,-1,-1,0] 0=[0] by decide,show right [-1,-1,-1,-1,0] 0=[0,-1,-1,0] by decide]
          rw [sound0 hn H, sound127 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,0] 1) * P (right [-1,-1,-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node42 n))
          rw [show left [-1,-1,-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,-1,-1,0] 1=[0,-1,0] by decide]
          rw [sound3 hn H, sound42 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,0] 2) * P (right [-1,-1,-1,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node28 n))
          rw [show left [-1,-1,-1,-1,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1,0] 2=[0,0] by decide]
          rw [sound28 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-1,0] 3) * P (right [-1,-1,-1,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node54 n))
          rw [show left [-1,-1,-1,-1,0] 3=[-1,-1,-1,0] by decide,show right [-1,-1,-1,-1,0] 3=[1] by decide]
          rw [sound54 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node129 (x : ℝ) : Row := rowRule x [-1,-1,0] 2 (node28 x) ![(embed ((node0 x) * (node34 x))), (embed ((node3 x) * (node32 x)))]
private theorem sound129 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,1] = (eval (P threeBase) (P fiveBase) (node129 n)) := by
  calc
    P [-1,-1,1] = _ := (congrArg P (by decide : [-1,-1,1] = bump [-1,-1,0] 2)).trans (H.raise [-1,-1,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node129, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0] 2)
      · exact (sound28 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,0] 0) * P (right [-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (embed ((node0 n) * (node34 n)))
          rw [show left [-1,-1,0] 0=[0] by decide,show right [-1,-1,0] 0=[0,0] by decide]
          rw [sound0 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-1,0] 1) * P (right [-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node32 n)))
          rw [show left [-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,0] 1=[1] by decide]
          rw [sound3 hn H, sound32 hn H, eval_embed]

noncomputable def node130 (x : ℝ) : Row := rowRule x [-1,-1,0,0] 0 (embed 0) ![(scale (node0 x) (node39 x)), (embed ((node3 x) * (node37 x))), (scale (node32 x) (node129 x))]
private theorem sound130 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0,0] = (eval (P threeBase) (P fiveBase) (node130 n)) := by
  calc
    P [0,-1,0,0] = _ := (congrArg P (by decide : [0,-1,0,0] = bump [-1,-1,0,0] 0)).trans (H.raise [-1,-1,0,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node130, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0,0] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,0,0] 0) * P (right [-1,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node39 n))
          rw [show left [-1,-1,0,0] 0=[0] by decide,show right [-1,-1,0,0] 0=[0,0,0] by decide]
          rw [sound0 hn H, sound39 hn H, eval_scale]
        · change P (left [-1,-1,0,0] 1) * P (right [-1,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node37 n)))
          rw [show left [-1,-1,0,0] 1=[-1,0] by decide,show right [-1,-1,0,0] 1=[1,0] by decide]
          rw [sound3 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,-1,0,0] 2) * P (right [-1,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node129 n))
          rw [show left [-1,-1,0,0] 2=[-1,-1,1] by decide,show right [-1,-1,0,0] 2=[1] by decide]
          rw [sound129 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node131 (x : ℝ) : Row := rowRule x [-1,-1,-1,0] 3 (embed 0) ![(scale (node0 x) (node42 x)), (embed ((node3 x) * (node34 x))), (scale (node32 x) (node28 x))]
private theorem sound131 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,-1,1] = (eval (P threeBase) (P fiveBase) (node131 n)) := by
  calc
    P [-1,-1,-1,1] = _ := (congrArg P (by decide : [-1,-1,-1,1] = bump [-1,-1,-1,0] 3)).trans (H.raise [-1,-1,-1,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node131, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,0] 0) * P (right [-1,-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node42 n))
          rw [show left [-1,-1,-1,0] 0=[0] by decide,show right [-1,-1,-1,0] 0=[0,-1,0] by decide]
          rw [sound0 hn H, sound42 hn H, eval_scale]
        · change P (left [-1,-1,-1,0] 1) * P (right [-1,-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node34 n)))
          rw [show left [-1,-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,-1,0] 1=[0,0] by decide]
          rw [sound3 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-1,-1,0] 2) * P (right [-1,-1,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node28 n))
          rw [show left [-1,-1,-1,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,0] 2=[1] by decide]
          rw [sound28 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node132 (x : ℝ) : Row := rowRule x [-1,-1,-1,0,0] 2 (node128 x) ![(scale (node0 x) (node130 x)), (scale (node3 x) (node39 x)), (scale (node37 x) (node28 x)), (scale (node32 x) (node131 x))]
private theorem sound132 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,0,0] = (eval (P threeBase) (P fiveBase) (node132 n)) := by
  calc
    P [-1,-1,0,0,0] = _ := (congrArg P (by decide : [-1,-1,0,0,0] = bump [-1,-1,-1,0,0] 2)).trans (H.raise [-1,-1,-1,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node132, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,0,0] 2)
      · exact (sound128 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,0,0] 0) * P (right [-1,-1,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node130 n))
          rw [show left [-1,-1,-1,0,0] 0=[0] by decide,show right [-1,-1,-1,0,0] 0=[0,-1,0,0] by decide]
          rw [sound0 hn H, sound130 hn H, eval_scale]
        · change P (left [-1,-1,-1,0,0] 1) * P (right [-1,-1,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node39 n))
          rw [show left [-1,-1,-1,0,0] 1=[-1,0] by decide,show right [-1,-1,-1,0,0] 1=[0,0,0] by decide]
          rw [sound3 hn H, sound39 hn H, eval_scale]
        · change P (left [-1,-1,-1,0,0] 2) * P (right [-1,-1,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node28 n))
          rw [show left [-1,-1,-1,0,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,0,0] 2=[1,0] by decide]
          rw [sound28 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,0,0] 3) * P (right [-1,-1,-1,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node131 n))
          rw [show left [-1,-1,-1,0,0] 3=[-1,-1,-1,1] by decide,show right [-1,-1,-1,0,0] 3=[1] by decide]
          rw [sound131 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node133 (x : ℝ) : Row := rowRule x [-1,-1,0,0] 3 (embed 0) ![(scale (node0 x) (node39 x)), (embed ((node3 x) * (node37 x))), (scale (node32 x) (node129 x))]
private theorem sound133 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,1] = (eval (P threeBase) (P fiveBase) (node133 n)) := by
  calc
    P [-1,-1,0,1] = _ := (congrArg P (by decide : [-1,-1,0,1] = bump [-1,-1,0,0] 3)).trans (H.raise [-1,-1,0,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node133, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,0,0] 0) * P (right [-1,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node39 n))
          rw [show left [-1,-1,0,0] 0=[0] by decide,show right [-1,-1,0,0] 0=[0,0,0] by decide]
          rw [sound0 hn H, sound39 hn H, eval_scale]
        · change P (left [-1,-1,0,0] 1) * P (right [-1,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node37 n)))
          rw [show left [-1,-1,0,0] 1=[-1,0] by decide,show right [-1,-1,0,0] 1=[1,0] by decide]
          rw [sound3 hn H, sound37 hn H, eval_embed]
        · change P (left [-1,-1,0,0] 2) * P (right [-1,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node129 n))
          rw [show left [-1,-1,0,0] 2=[-1,-1,1] by decide,show right [-1,-1,0,0] 2=[1] by decide]
          rw [sound129 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node134 (x : ℝ) : Row := rowRule x [-1,-1,0,0,0] 1 (node132 x) ![(scale (node0 x) (node117 x)), (scale (node3 x) (node110 x)), (scale (node37 x) (node129 x)), (scale (node32 x) (node133 x))]
private theorem sound134 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,0,0,0] = (eval (P threeBase) (P fiveBase) (node134 n)) := by
  calc
    P [-1,0,0,0,0] = _ := (congrArg P (by decide : [-1,0,0,0,0] = bump [-1,-1,0,0,0] 1)).trans (H.raise [-1,-1,0,0,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node134, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0,0,0] 1)
      · exact (sound132 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,0,0,0] 0) * P (right [-1,-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node117 n))
          rw [show left [-1,-1,0,0,0] 0=[0] by decide,show right [-1,-1,0,0,0] 0=[0,0,0,0] by decide]
          rw [sound0 hn H, sound117 hn H, eval_scale]
        · change P (left [-1,-1,0,0,0] 1) * P (right [-1,-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node110 n))
          rw [show left [-1,-1,0,0,0] 1=[-1,0] by decide,show right [-1,-1,0,0,0] 1=[1,0,0] by decide]
          rw [sound3 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,-1,0,0,0] 2) * P (right [-1,-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node129 n))
          rw [show left [-1,-1,0,0,0] 2=[-1,-1,1] by decide,show right [-1,-1,0,0,0] 2=[1,0] by decide]
          rw [sound129 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [-1,-1,0,0,0] 3) * P (right [-1,-1,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node133 n))
          rw [show left [-1,-1,0,0,0] 3=[-1,-1,0,1] by decide,show right [-1,-1,0,0,0] 3=[1] by decide]
          rw [sound133 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node135 (x : ℝ) : Row := (node118 x)
private theorem sound135 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,0,0] = (eval (P threeBase) (P fiveBase) (node135 n)) := by
  exact (H.reverse [1,0,0,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound118 hn H)

noncomputable def node136 (x : ℝ) : Row := rowRule x [-1,0,0,0,0] 0 (node134 x) ![(scale (node0 x) (node135 x)), (scale (node38 x) (node110 x)), (scale (node37 x) (node111 x)), (scale (node32 x) (node112 x))]
private theorem sound136 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,0,0] = (eval (P threeBase) (P fiveBase) (node136 n)) := by
  calc
    P [0,0,0,0,0] = _ := (congrArg P (by decide : [0,0,0,0,0] = bump [-1,0,0,0,0] 0)).trans (H.raise [-1,0,0,0,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node136, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,0,0,0] 0)
      · exact (sound134 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,0,0,0,0] 0) * P (right [-1,0,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node135 n))
          rw [show left [-1,0,0,0,0] 0=[0] by decide,show right [-1,0,0,0,0] 0=[1,0,0,0] by decide]
          rw [sound0 hn H, sound135 hn H, eval_scale]
        · change P (left [-1,0,0,0,0] 1) * P (right [-1,0,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node38 n) (node110 n))
          rw [show left [-1,0,0,0,0] 1=[-1,1] by decide,show right [-1,0,0,0,0] 1=[1,0,0] by decide]
          rw [sound38 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,0,0,0,0] 2) * P (right [-1,0,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node111 n))
          rw [show left [-1,0,0,0,0] 2=[-1,0,1] by decide,show right [-1,0,0,0,0] 2=[1,0] by decide]
          rw [sound111 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [-1,0,0,0,0] 3) * P (right [-1,0,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node112 n))
          rw [show left [-1,0,0,0,0] 3=[-1,0,0,1] by decide,show right [-1,0,0,0,0] 3=[1] by decide]
          rw [sound112 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node137 (x : ℝ) : Row := rowRule x [0,0,0,0,0] 4 (node136 x) ![(scale (node32 x) (node135 x)), (scale (node35 x) (node110 x)), (scale (node37 x) (node40 x)), (scale (node32 x) (node118 x))]
private theorem sound137 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,0,1] = (eval (P threeBase) (P fiveBase) (node137 n)) := by
  calc
    P [0,0,0,0,1] = _ := (congrArg P (by decide : [0,0,0,0,1] = bump [0,0,0,0,0] 4)).trans (H.raise [0,0,0,0,0] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node137, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0,0] 4)
      · exact (sound136 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,0,0] 0) * P (right [0,0,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node135 n))
          rw [show left [0,0,0,0,0] 0=[1] by decide,show right [0,0,0,0,0] 0=[1,0,0,0] by decide]
          rw [sound32 hn H, sound135 hn H, eval_scale]
        · change P (left [0,0,0,0,0] 1) * P (right [0,0,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node110 n))
          rw [show left [0,0,0,0,0] 1=[0,1] by decide,show right [0,0,0,0,0] 1=[1,0,0] by decide]
          rw [sound35 hn H, sound110 hn H, eval_scale]
        · change P (left [0,0,0,0,0] 2) * P (right [0,0,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node40 n))
          rw [show left [0,0,0,0,0] 2=[0,0,1] by decide,show right [0,0,0,0,0] 2=[1,0] by decide]
          rw [sound40 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [0,0,0,0,0] 3) * P (right [0,0,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node118 n))
          rw [show left [0,0,0,0,0] 3=[0,0,0,1] by decide,show right [0,0,0,0,0] 3=[1] by decide]
          rw [sound118 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node138 (x : ℝ) : Row := rowRule x [0,0,0,0,0] 3 (node136 x) ![(scale (node32 x) (node135 x)), (scale (node35 x) (node110 x)), (scale (node37 x) (node40 x)), (scale (node32 x) (node118 x))]
private theorem sound138 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,1,0] = (eval (P threeBase) (P fiveBase) (node138 n)) := by
  calc
    P [0,0,0,1,0] = _ := (congrArg P (by decide : [0,0,0,1,0] = bump [0,0,0,0,0] 3)).trans (H.raise [0,0,0,0,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node138, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0,0] 3)
      · exact (sound136 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,0,0] 0) * P (right [0,0,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node135 n))
          rw [show left [0,0,0,0,0] 0=[1] by decide,show right [0,0,0,0,0] 0=[1,0,0,0] by decide]
          rw [sound32 hn H, sound135 hn H, eval_scale]
        · change P (left [0,0,0,0,0] 1) * P (right [0,0,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node110 n))
          rw [show left [0,0,0,0,0] 1=[0,1] by decide,show right [0,0,0,0,0] 1=[1,0,0] by decide]
          rw [sound35 hn H, sound110 hn H, eval_scale]
        · change P (left [0,0,0,0,0] 2) * P (right [0,0,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node40 n))
          rw [show left [0,0,0,0,0] 2=[0,0,1] by decide,show right [0,0,0,0,0] 2=[1,0] by decide]
          rw [sound40 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [0,0,0,0,0] 3) * P (right [0,0,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node118 n))
          rw [show left [0,0,0,0,0] 3=[0,0,0,1] by decide,show right [0,0,0,0,0] 3=[1] by decide]
          rw [sound118 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node139 (x : ℝ) : Row := rowRule x [-1,-1,0,0,0] 0 (node132 x) ![(scale (node0 x) (node117 x)), (scale (node3 x) (node110 x)), (scale (node37 x) (node129 x)), (scale (node32 x) (node133 x))]
private theorem sound139 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0,0,0] = (eval (P threeBase) (P fiveBase) (node139 n)) := by
  calc
    P [0,-1,0,0,0] = _ := (congrArg P (by decide : [0,-1,0,0,0] = bump [-1,-1,0,0,0] 0)).trans (H.raise [-1,-1,0,0,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node139, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0,0,0] 0)
      · exact (sound132 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,0,0,0] 0) * P (right [-1,-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node117 n))
          rw [show left [-1,-1,0,0,0] 0=[0] by decide,show right [-1,-1,0,0,0] 0=[0,0,0,0] by decide]
          rw [sound0 hn H, sound117 hn H, eval_scale]
        · change P (left [-1,-1,0,0,0] 1) * P (right [-1,-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node110 n))
          rw [show left [-1,-1,0,0,0] 1=[-1,0] by decide,show right [-1,-1,0,0,0] 1=[1,0,0] by decide]
          rw [sound3 hn H, sound110 hn H, eval_scale]
        · change P (left [-1,-1,0,0,0] 2) * P (right [-1,-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node129 n))
          rw [show left [-1,-1,0,0,0] 2=[-1,-1,1] by decide,show right [-1,-1,0,0,0] 2=[1,0] by decide]
          rw [sound129 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [-1,-1,0,0,0] 3) * P (right [-1,-1,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node133 n))
          rw [show left [-1,-1,0,0,0] 3=[-1,-1,0,1] by decide,show right [-1,-1,0,0,0] 3=[1] by decide]
          rw [sound133 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node140 (x : ℝ) : Row := (node139 x)
private theorem sound140 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,-1,0] = (eval (P threeBase) (P fiveBase) (node140 n)) := by
  exact (H.reverse [0,0,0,-1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound139 hn H)

noncomputable def node141 (x : ℝ) : Row := rowRule x [0,0,0,-1,0] 4 (node140 x) ![(scale (node32 x) (node126 x)), (scale (node35 x) (node115 x)), (scale (node34 x) (node40 x)), (scale (node32 x) (node117 x))]
private theorem sound141 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,-1,1] = (eval (P threeBase) (P fiveBase) (node141 n)) := by
  calc
    P [0,0,0,-1,1] = _ := (congrArg P (by decide : [0,0,0,-1,1] = bump [0,0,0,-1,0] 4)).trans (H.raise [0,0,0,-1,0] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node141, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,-1,0] 4)
      · exact (sound140 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,-1,0] 0) * P (right [0,0,0,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node126 n))
          rw [show left [0,0,0,-1,0] 0=[1] by decide,show right [0,0,0,-1,0] 0=[1,0,-1,0] by decide]
          rw [sound32 hn H, sound126 hn H, eval_scale]
        · change P (left [0,0,0,-1,0] 1) * P (right [0,0,0,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node115 n))
          rw [show left [0,0,0,-1,0] 1=[0,1] by decide,show right [0,0,0,-1,0] 1=[1,-1,0] by decide]
          rw [sound35 hn H, sound115 hn H, eval_scale]
        · change P (left [0,0,0,-1,0] 2) * P (right [0,0,0,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node40 n))
          rw [show left [0,0,0,-1,0] 2=[0,0,1] by decide,show right [0,0,0,-1,0] 2=[0,0] by decide]
          rw [sound40 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [0,0,0,-1,0] 3) * P (right [0,0,0,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node117 n))
          rw [show left [0,0,0,-1,0] 3=[0,0,0,0] by decide,show right [0,0,0,-1,0] 3=[1] by decide]
          rw [sound117 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node142 (x : ℝ) : Row := (node124 x)
private theorem sound142 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,-1,1] = (eval (P threeBase) (P fiveBase) (node142 n)) := by
  exact (H.reverse [1,0,-1,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound124 hn H)

noncomputable def node143 (x : ℝ) : Row := rowRule x [0,0,0,-1,1] 2 (node141 x) ![(scale (node32 x) (node142 x)), (scale (node35 x) (node45 x)), (scale (node35 x) (node40 x)), (scale (node44 x) (node117 x))]
private theorem sound143 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,-1,1] = (eval (P threeBase) (P fiveBase) (node143 n)) := by
  calc
    P [0,0,1,-1,1] = _ := (congrArg P (by decide : [0,0,1,-1,1] = bump [0,0,0,-1,1] 2)).trans (H.raise [0,0,0,-1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node143, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,-1,1] 2)
      · exact (sound141 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,-1,1] 0) * P (right [0,0,0,-1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node142 n))
          rw [show left [0,0,0,-1,1] 0=[1] by decide,show right [0,0,0,-1,1] 0=[1,0,-1,1] by decide]
          rw [sound32 hn H, sound142 hn H, eval_scale]
        · change P (left [0,0,0,-1,1] 1) * P (right [0,0,0,-1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node45 n))
          rw [show left [0,0,0,-1,1] 1=[0,1] by decide,show right [0,0,0,-1,1] 1=[1,-1,1] by decide]
          rw [sound35 hn H, sound45 hn H, eval_scale]
        · change P (left [0,0,0,-1,1] 2) * P (right [0,0,0,-1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node40 n))
          rw [show left [0,0,0,-1,1] 2=[0,0,1] by decide,show right [0,0,0,-1,1] 2=[0,1] by decide]
          rw [sound40 hn H, sound35 hn H, eval_scale]; ring
        · change P (left [0,0,0,-1,1] 3) * P (right [0,0,0,-1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node117 n))
          rw [show left [0,0,0,-1,1] 3=[0,0,0,0] by decide,show right [0,0,0,-1,1] 3=[2] by decide]
          rw [sound117 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node144 (x : ℝ) : Row := rowRule x [0,0,0,0,0] 2 (node136 x) ![(scale (node32 x) (node135 x)), (scale (node35 x) (node110 x)), (scale (node37 x) (node40 x)), (scale (node32 x) (node118 x))]
private theorem sound144 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,0,0] = (eval (P threeBase) (P fiveBase) (node144 n)) := by
  calc
    P [0,0,1,0,0] = _ := (congrArg P (by decide : [0,0,1,0,0] = bump [0,0,0,0,0] 2)).trans (H.raise [0,0,0,0,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node144, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0,0] 2)
      · exact (sound136 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,0,0] 0) * P (right [0,0,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node135 n))
          rw [show left [0,0,0,0,0] 0=[1] by decide,show right [0,0,0,0,0] 0=[1,0,0,0] by decide]
          rw [sound32 hn H, sound135 hn H, eval_scale]
        · change P (left [0,0,0,0,0] 1) * P (right [0,0,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node110 n))
          rw [show left [0,0,0,0,0] 1=[0,1] by decide,show right [0,0,0,0,0] 1=[1,0,0] by decide]
          rw [sound35 hn H, sound110 hn H, eval_scale]
        · change P (left [0,0,0,0,0] 2) * P (right [0,0,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node40 n))
          rw [show left [0,0,0,0,0] 2=[0,0,1] by decide,show right [0,0,0,0,0] 2=[1,0] by decide]
          rw [sound40 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [0,0,0,0,0] 3) * P (right [0,0,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node118 n))
          rw [show left [0,0,0,0,0] 3=[0,0,0,1] by decide,show right [0,0,0,0,0] 3=[1] by decide]
          rw [sound118 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node145 (x : ℝ) : Row := rowRule x [-1,-1,-1,0,0] 1 (node128 x) ![(scale (node0 x) (node130 x)), (scale (node3 x) (node39 x)), (scale (node37 x) (node28 x)), (scale (node32 x) (node131 x))]
private theorem sound145 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-1,0,0] = (eval (P threeBase) (P fiveBase) (node145 n)) := by
  calc
    P [-1,0,-1,0,0] = _ := (congrArg P (by decide : [-1,0,-1,0,0] = bump [-1,-1,-1,0,0] 1)).trans (H.raise [-1,-1,-1,0,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node145, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,0,0] 1)
      · exact (sound128 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,0,0] 0) * P (right [-1,-1,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node130 n))
          rw [show left [-1,-1,-1,0,0] 0=[0] by decide,show right [-1,-1,-1,0,0] 0=[0,-1,0,0] by decide]
          rw [sound0 hn H, sound130 hn H, eval_scale]
        · change P (left [-1,-1,-1,0,0] 1) * P (right [-1,-1,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node39 n))
          rw [show left [-1,-1,-1,0,0] 1=[-1,0] by decide,show right [-1,-1,-1,0,0] 1=[0,0,0] by decide]
          rw [sound3 hn H, sound39 hn H, eval_scale]
        · change P (left [-1,-1,-1,0,0] 2) * P (right [-1,-1,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node28 n))
          rw [show left [-1,-1,-1,0,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,0,0] 2=[1,0] by decide]
          rw [sound28 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,0,0] 3) * P (right [-1,-1,-1,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node131 n))
          rw [show left [-1,-1,-1,0,0] 3=[-1,-1,-1,1] by decide,show right [-1,-1,-1,0,0] 3=[1] by decide]
          rw [sound131 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node146 (x : ℝ) : Row := (node116 x)
private theorem sound146 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,0,0] = (eval (P threeBase) (P fiveBase) (node146 n)) := by
  exact (H.reverse [1,-1,0,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound116 hn H)

noncomputable def node147 (x : ℝ) : Row := rowRule x [-1,0,-1,0] 3 (embed 0) ![(scale (node0 x) (node115 x)), (embed ((node38 x) * (node34 x))), (scale (node32 x) (node36 x))]
private theorem sound147 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,0,-1,1] = (eval (P threeBase) (P fiveBase) (node147 n)) := by
  calc
    P [-1,0,-1,1] = _ := (congrArg P (by decide : [-1,0,-1,1] = bump [-1,0,-1,0] 3)).trans (H.raise [-1,0,-1,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node147, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,-1,0] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,0,-1,0] 0) * P (right [-1,0,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node115 n))
          rw [show left [-1,0,-1,0] 0=[0] by decide,show right [-1,0,-1,0] 0=[1,-1,0] by decide]
          rw [sound0 hn H, sound115 hn H, eval_scale]
        · change P (left [-1,0,-1,0] 1) * P (right [-1,0,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node38 n) * (node34 n)))
          rw [show left [-1,0,-1,0] 1=[-1,1] by decide,show right [-1,0,-1,0] 1=[0,0] by decide]
          rw [sound38 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,0,-1,0] 2) * P (right [-1,0,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node36 n))
          rw [show left [-1,0,-1,0] 2=[-1,0,0] by decide,show right [-1,0,-1,0] 2=[1] by decide]
          rw [sound36 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node148 (x : ℝ) : Row := rowRule x [-1,0,-1,0,0] 0 (node145 x) ![(scale (node0 x) (node146 x)), (scale (node38 x) (node39 x)), (scale (node37 x) (node36 x)), (scale (node32 x) (node147 x))]
private theorem sound148 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,-1,0,0] = (eval (P threeBase) (P fiveBase) (node148 n)) := by
  calc
    P [0,0,-1,0,0] = _ := (congrArg P (by decide : [0,0,-1,0,0] = bump [-1,0,-1,0,0] 0)).trans (H.raise [-1,0,-1,0,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node148, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,0,-1,0,0] 0)
      · exact (sound145 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,0,-1,0,0] 0) * P (right [-1,0,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node146 n))
          rw [show left [-1,0,-1,0,0] 0=[0] by decide,show right [-1,0,-1,0,0] 0=[1,-1,0,0] by decide]
          rw [sound0 hn H, sound146 hn H, eval_scale]
        · change P (left [-1,0,-1,0,0] 1) * P (right [-1,0,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node38 n) (node39 n))
          rw [show left [-1,0,-1,0,0] 1=[-1,1] by decide,show right [-1,0,-1,0,0] 1=[0,0,0] by decide]
          rw [sound38 hn H, sound39 hn H, eval_scale]
        · change P (left [-1,0,-1,0,0] 2) * P (right [-1,0,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node36 n))
          rw [show left [-1,0,-1,0,0] 2=[-1,0,0] by decide,show right [-1,0,-1,0,0] 2=[1,0] by decide]
          rw [sound36 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [-1,0,-1,0,0] 3) * P (right [-1,0,-1,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node147 n))
          rw [show left [-1,0,-1,0,0] 3=[-1,0,-1,1] by decide,show right [-1,0,-1,0,0] 3=[1] by decide]
          rw [sound147 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node149 (x : ℝ) : Row := rowRule x [0,0,-1,0,0] 4 (node148 x) ![(scale (node32 x) (node146 x)), (scale (node35 x) (node39 x)), (scale (node37 x) (node39 x)), (scale (node32 x) (node116 x))]
private theorem sound149 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,-1,0,1] = (eval (P threeBase) (P fiveBase) (node149 n)) := by
  calc
    P [0,0,-1,0,1] = _ := (congrArg P (by decide : [0,0,-1,0,1] = bump [0,0,-1,0,0] 4)).trans (H.raise [0,0,-1,0,0] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node149, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,0,0] 4)
      · exact (sound148 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,-1,0,0] 0) * P (right [0,0,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node146 n))
          rw [show left [0,0,-1,0,0] 0=[1] by decide,show right [0,0,-1,0,0] 0=[1,-1,0,0] by decide]
          rw [sound32 hn H, sound146 hn H, eval_scale]
        · change P (left [0,0,-1,0,0] 1) * P (right [0,0,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node39 n))
          rw [show left [0,0,-1,0,0] 1=[0,1] by decide,show right [0,0,-1,0,0] 1=[0,0,0] by decide]
          rw [sound35 hn H, sound39 hn H, eval_scale]
        · change P (left [0,0,-1,0,0] 2) * P (right [0,0,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node39 n))
          rw [show left [0,0,-1,0,0] 2=[0,0,0] by decide,show right [0,0,-1,0,0] 2=[1,0] by decide]
          rw [sound39 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [0,0,-1,0,0] 3) * P (right [0,0,-1,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node116 n))
          rw [show left [0,0,-1,0,0] 3=[0,0,-1,1] by decide,show right [0,0,-1,0,0] 3=[1] by decide]
          rw [sound116 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node150 (x : ℝ) : Row := rowRule x [0,0,-1,0,1] 1 (node149 x) ![(scale (node32 x) (node124 x)), (scale (node35 x) (node40 x)), (scale (node123 x) (node39 x)), (scale (node44 x) (node116 x))]
private theorem sound150 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,-1,0,1] = (eval (P threeBase) (P fiveBase) (node150 n)) := by
  calc
    P [0,1,-1,0,1] = _ := (congrArg P (by decide : [0,1,-1,0,1] = bump [0,0,-1,0,1] 1)).trans (H.raise [0,0,-1,0,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node150, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,0,1] 1)
      · exact (sound149 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,-1,0,1] 0) * P (right [0,0,-1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node124 n))
          rw [show left [0,0,-1,0,1] 0=[1] by decide,show right [0,0,-1,0,1] 0=[1,-1,0,1] by decide]
          rw [sound32 hn H, sound124 hn H, eval_scale]
        · change P (left [0,0,-1,0,1] 1) * P (right [0,0,-1,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node40 n))
          rw [show left [0,0,-1,0,1] 1=[0,1] by decide,show right [0,0,-1,0,1] 1=[0,0,1] by decide]
          rw [sound35 hn H, sound40 hn H, eval_scale]
        · change P (left [0,0,-1,0,1] 2) * P (right [0,0,-1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node39 n))
          rw [show left [0,0,-1,0,1] 2=[0,0,0] by decide,show right [0,0,-1,0,1] 2=[1,1] by decide]
          rw [sound39 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [0,0,-1,0,1] 3) * P (right [0,0,-1,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node116 n))
          rw [show left [0,0,-1,0,1] 3=[0,0,-1,1] by decide,show right [0,0,-1,0,1] 3=[2] by decide]
          rw [sound116 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node151 (x : ℝ) : Row := rowRule x [0,0,-1,0,0] 3 (node148 x) ![(scale (node32 x) (node146 x)), (scale (node35 x) (node39 x)), (scale (node37 x) (node39 x)), (scale (node32 x) (node116 x))]
private theorem sound151 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,-1,1,0] = (eval (P threeBase) (P fiveBase) (node151 n)) := by
  calc
    P [0,0,-1,1,0] = _ := (congrArg P (by decide : [0,0,-1,1,0] = bump [0,0,-1,0,0] 3)).trans (H.raise [0,0,-1,0,0] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node151, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,0,0] 3)
      · exact (sound148 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,-1,0,0] 0) * P (right [0,0,-1,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node146 n))
          rw [show left [0,0,-1,0,0] 0=[1] by decide,show right [0,0,-1,0,0] 0=[1,-1,0,0] by decide]
          rw [sound32 hn H, sound146 hn H, eval_scale]
        · change P (left [0,0,-1,0,0] 1) * P (right [0,0,-1,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node39 n))
          rw [show left [0,0,-1,0,0] 1=[0,1] by decide,show right [0,0,-1,0,0] 1=[0,0,0] by decide]
          rw [sound35 hn H, sound39 hn H, eval_scale]
        · change P (left [0,0,-1,0,0] 2) * P (right [0,0,-1,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node39 n))
          rw [show left [0,0,-1,0,0] 2=[0,0,0] by decide,show right [0,0,-1,0,0] 2=[1,0] by decide]
          rw [sound39 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [0,0,-1,0,0] 3) * P (right [0,0,-1,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node116 n))
          rw [show left [0,0,-1,0,0] 3=[0,0,-1,1] by decide,show right [0,0,-1,0,0] 3=[1] by decide]
          rw [sound116 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node152 (x : ℝ) : Row := (node122 x)
private theorem sound152 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,1,0] = (eval (P threeBase) (P fiveBase) (node152 n)) := by
  exact (H.reverse [1,-1,1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound122 hn H)

noncomputable def node153 (x : ℝ) : ℝ := rule x [0,1] 1 0 ![(node32 x) * (node44 x)]
private theorem sound153 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,2] = (node153 n) := by
  calc
    P [0,2] = _ := (congrArg P (by decide : [0,2] = bump [0,1] 1)).trans (H.raise [0,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node153]
      apply congrArg₂ (rule (n:ℝ) [0,1] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [0,1] 0) * P (right [0,1] 0) = (node32 n) * (node44 n)
          rw [show left [0,1] 0=[1] by decide,show right [0,1] 0=[2] by decide]
          rw [sound32 hn H, sound44 hn H]

noncomputable def node154 (x : ℝ) : ℝ := (node153 x)
private theorem sound154 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0] = (node154 n) := by
  exact (H.reverse [2,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound153 hn H)

noncomputable def node155 (x : ℝ) : Row := rowRule x [0,0,-1,1] 3 (embed 0) ![(scale (node32 x) (node45 x)), (embed ((node35 x) * (node35 x))), (scale (node44 x) (node39 x))]
private theorem sound155 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,-1,2] = (eval (P threeBase) (P fiveBase) (node155 n)) := by
  calc
    P [0,0,-1,2] = _ := (congrArg P (by decide : [0,0,-1,2] = bump [0,0,-1,1] 3)).trans (H.raise [0,0,-1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node155, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,-1,1] 0) * P (right [0,0,-1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node45 n))
          rw [show left [0,0,-1,1] 0=[1] by decide,show right [0,0,-1,1] 0=[1,-1,1] by decide]
          rw [sound32 hn H, sound45 hn H, eval_scale]
        · change P (left [0,0,-1,1] 1) * P (right [0,0,-1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node35 n)))
          rw [show left [0,0,-1,1] 1=[0,1] by decide,show right [0,0,-1,1] 1=[0,1] by decide]
          rw [sound35 hn H, eval_embed]
        · change P (left [0,0,-1,1] 2) * P (right [0,0,-1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node39 n))
          rw [show left [0,0,-1,1] 2=[0,0,0] by decide,show right [0,0,-1,1] 2=[2] by decide]
          rw [sound39 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node156 (x : ℝ) : Row := rowRule x [0,0,-1,1,0] 1 (node151 x) ![(scale (node32 x) (node152 x)), (scale (node35 x) (node41 x)), (scale (node154 x) (node39 x)), (scale (node32 x) (node155 x))]
private theorem sound156 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,-1,1,0] = (eval (P threeBase) (P fiveBase) (node156 n)) := by
  calc
    P [0,1,-1,1,0] = _ := (congrArg P (by decide : [0,1,-1,1,0] = bump [0,0,-1,1,0] 1)).trans (H.raise [0,0,-1,1,0] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node156, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,1,0] 1)
      · exact (sound151 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,-1,1,0] 0) * P (right [0,0,-1,1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node152 n))
          rw [show left [0,0,-1,1,0] 0=[1] by decide,show right [0,0,-1,1,0] 0=[1,-1,1,0] by decide]
          rw [sound32 hn H, sound152 hn H, eval_scale]
        · change P (left [0,0,-1,1,0] 1) * P (right [0,0,-1,1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node41 n))
          rw [show left [0,0,-1,1,0] 1=[0,1] by decide,show right [0,0,-1,1,0] 1=[0,1,0] by decide]
          rw [sound35 hn H, sound41 hn H, eval_scale]
        · change P (left [0,0,-1,1,0] 2) * P (right [0,0,-1,1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node154 n) (node39 n))
          rw [show left [0,0,-1,1,0] 2=[0,0,0] by decide,show right [0,0,-1,1,0] 2=[2,0] by decide]
          rw [sound39 hn H, sound154 hn H, eval_scale]; ring
        · change P (left [0,0,-1,1,0] 3) * P (right [0,0,-1,1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node155 n))
          rw [show left [0,0,-1,1,0] 3=[0,0,-1,2] by decide,show right [0,0,-1,1,0] 3=[1] by decide]
          rw [sound155 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node157 (x : ℝ) : Row := rowRule x [0,0,0,-1,1] 1 (node141 x) ![(scale (node32 x) (node142 x)), (scale (node35 x) (node45 x)), (scale (node35 x) (node40 x)), (scale (node44 x) (node117 x))]
private theorem sound157 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,0,-1,1] = (eval (P threeBase) (P fiveBase) (node157 n)) := by
  calc
    P [0,1,0,-1,1] = _ := (congrArg P (by decide : [0,1,0,-1,1] = bump [0,0,0,-1,1] 1)).trans (H.raise [0,0,0,-1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node157, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,-1,1] 1)
      · exact (sound141 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,-1,1] 0) * P (right [0,0,0,-1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node142 n))
          rw [show left [0,0,0,-1,1] 0=[1] by decide,show right [0,0,0,-1,1] 0=[1,0,-1,1] by decide]
          rw [sound32 hn H, sound142 hn H, eval_scale]
        · change P (left [0,0,0,-1,1] 1) * P (right [0,0,0,-1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node45 n))
          rw [show left [0,0,0,-1,1] 1=[0,1] by decide,show right [0,0,0,-1,1] 1=[1,-1,1] by decide]
          rw [sound35 hn H, sound45 hn H, eval_scale]
        · change P (left [0,0,0,-1,1] 2) * P (right [0,0,0,-1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node40 n))
          rw [show left [0,0,0,-1,1] 2=[0,0,1] by decide,show right [0,0,0,-1,1] 2=[0,1] by decide]
          rw [sound40 hn H, sound35 hn H, eval_scale]; ring
        · change P (left [0,0,0,-1,1] 3) * P (right [0,0,0,-1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node117 n))
          rw [show left [0,0,0,-1,1] 3=[0,0,0,0] by decide,show right [0,0,0,-1,1] 3=[2] by decide]
          rw [sound117 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node158 (x : ℝ) : Row := rowRule x [0,-1,0,0,0] 4 (node139 x) ![(scale (node32 x) (node117 x)), (scale (node34 x) (node110 x)), (scale (node37 x) (node43 x)), (scale (node32 x) (node125 x))]
private theorem sound158 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0,0,1] = (eval (P threeBase) (P fiveBase) (node158 n)) := by
  calc
    P [0,-1,0,0,1] = _ := (congrArg P (by decide : [0,-1,0,0,1] = bump [0,-1,0,0,0] 4)).trans (H.raise [0,-1,0,0,0] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node158, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,0,0] 4)
      · exact (sound139 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,0,0,0] 0) * P (right [0,-1,0,0,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node117 n))
          rw [show left [0,-1,0,0,0] 0=[1] by decide,show right [0,-1,0,0,0] 0=[0,0,0,0] by decide]
          rw [sound32 hn H, sound117 hn H, eval_scale]
        · change P (left [0,-1,0,0,0] 1) * P (right [0,-1,0,0,0] 1) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node110 n))
          rw [show left [0,-1,0,0,0] 1=[0,0] by decide,show right [0,-1,0,0,0] 1=[1,0,0] by decide]
          rw [sound34 hn H, sound110 hn H, eval_scale]
        · change P (left [0,-1,0,0,0] 2) * P (right [0,-1,0,0,0] 2) = eval (P threeBase) (P fiveBase) (scale (node37 n) (node43 n))
          rw [show left [0,-1,0,0,0] 2=[0,-1,1] by decide,show right [0,-1,0,0,0] 2=[1,0] by decide]
          rw [sound43 hn H, sound37 hn H, eval_scale]; ring
        · change P (left [0,-1,0,0,0] 3) * P (right [0,-1,0,0,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node125 n))
          rw [show left [0,-1,0,0,0] 3=[0,-1,0,1] by decide,show right [0,-1,0,0,0] 3=[1] by decide]
          rw [sound125 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node159 (x : ℝ) : Row := rowRule x [0,0,1] 0 (node40 x) ![(embed ((node32 x) * (node123 x))), (embed ((node35 x) * (node44 x)))]
private theorem sound159 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1] = (eval (P threeBase) (P fiveBase) (node159 n)) := by
  calc
    P [1,0,1] = _ := (congrArg P (by decide : [1,0,1] = bump [0,0,1] 0)).trans (H.raise [0,0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node159, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1] 0)
      · exact (sound40 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,1] 0) * P (right [0,0,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node123 n)))
          rw [show left [0,0,1] 0=[1] by decide,show right [0,0,1] 0=[1,1] by decide]
          rw [sound32 hn H, sound123 hn H, eval_embed]
        · change P (left [0,0,1] 1) * P (right [0,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node44 n)))
          rw [show left [0,0,1] 1=[0,1] by decide,show right [0,0,1] 1=[2] by decide]
          rw [sound35 hn H, sound44 hn H, eval_embed]

noncomputable def node160 (x : ℝ) : Row := rowRule x [0,-1,0,0,1] 0 (node158 x) ![(scale (node32 x) (node118 x)), (scale (node34 x) (node159 x)), (scale (node123 x) (node43 x)), (scale (node44 x) (node125 x))]
private theorem sound160 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,0,0,1] = (eval (P threeBase) (P fiveBase) (node160 n)) := by
  calc
    P [1,-1,0,0,1] = _ := (congrArg P (by decide : [1,-1,0,0,1] = bump [0,-1,0,0,1] 0)).trans (H.raise [0,-1,0,0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node160, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,0,1] 0)
      · exact (sound158 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,0,0,1] 0) * P (right [0,-1,0,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node118 n))
          rw [show left [0,-1,0,0,1] 0=[1] by decide,show right [0,-1,0,0,1] 0=[0,0,0,1] by decide]
          rw [sound32 hn H, sound118 hn H, eval_scale]
        · change P (left [0,-1,0,0,1] 1) * P (right [0,-1,0,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node159 n))
          rw [show left [0,-1,0,0,1] 1=[0,0] by decide,show right [0,-1,0,0,1] 1=[1,0,1] by decide]
          rw [sound34 hn H, sound159 hn H, eval_scale]
        · change P (left [0,-1,0,0,1] 2) * P (right [0,-1,0,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node43 n))
          rw [show left [0,-1,0,0,1] 2=[0,-1,1] by decide,show right [0,-1,0,0,1] 2=[1,1] by decide]
          rw [sound43 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [0,-1,0,0,1] 3) * P (right [0,-1,0,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node125 n))
          rw [show left [0,-1,0,0,1] 3=[0,-1,0,1] by decide,show right [0,-1,0,0,1] 3=[2] by decide]
          rw [sound125 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node161 (x : ℝ) : Row := rowRule x [-1,-1,-1,-1,0] 2 (node77 x) ![(scale (node0 x) (node127 x)), (scale (node3 x) (node42 x)), (scale (node34 x) (node28 x)), (scale (node32 x) (node54 x))]
private theorem sound161 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,-1,0] = (eval (P threeBase) (P fiveBase) (node161 n)) := by
  calc
    P [-1,-1,0,-1,0] = _ := (congrArg P (by decide : [-1,-1,0,-1,0] = bump [-1,-1,-1,-1,0] 2)).trans (H.raise [-1,-1,-1,-1,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node161, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,-1,0] 2)
      · exact (sound77 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,-1,0] 0) * P (right [-1,-1,-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node127 n))
          rw [show left [-1,-1,-1,-1,0] 0=[0] by decide,show right [-1,-1,-1,-1,0] 0=[0,-1,-1,0] by decide]
          rw [sound0 hn H, sound127 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,0] 1) * P (right [-1,-1,-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node42 n))
          rw [show left [-1,-1,-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,-1,-1,0] 1=[0,-1,0] by decide]
          rw [sound3 hn H, sound42 hn H, eval_scale]
        · change P (left [-1,-1,-1,-1,0] 2) * P (right [-1,-1,-1,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node28 n))
          rw [show left [-1,-1,-1,-1,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,-1,0] 2=[0,0] by decide]
          rw [sound28 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [-1,-1,-1,-1,0] 3) * P (right [-1,-1,-1,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node54 n))
          rw [show left [-1,-1,-1,-1,0] 3=[-1,-1,-1,0] by decide,show right [-1,-1,-1,-1,0] 3=[1] by decide]
          rw [sound54 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node162 (x : ℝ) : Row := (node130 x)
private theorem sound162 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,-1,0] = (eval (P threeBase) (P fiveBase) (node162 n)) := by
  exact (H.reverse [0,0,-1,0] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound130 hn H)

noncomputable def node163 (x : ℝ) : Row := rowRule x [-1,-1,-1,0] 2 (embed 0) ![(scale (node0 x) (node42 x)), (embed ((node3 x) * (node34 x))), (scale (node32 x) (node28 x))]
private theorem sound163 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [-1,-1,0,0] = (eval (P threeBase) (P fiveBase) (node163 n)) := by
  calc
    P [-1,-1,0,0] = _ := (congrArg P (by decide : [-1,-1,0,0] = bump [-1,-1,-1,0] 2)).trans (H.raise [-1,-1,-1,0] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node163, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,-1,0] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [-1,-1,-1,0] 0) * P (right [-1,-1,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node42 n))
          rw [show left [-1,-1,-1,0] 0=[0] by decide,show right [-1,-1,-1,0] 0=[0,-1,0] by decide]
          rw [sound0 hn H, sound42 hn H, eval_scale]
        · change P (left [-1,-1,-1,0] 1) * P (right [-1,-1,-1,0] 1) = eval (P threeBase) (P fiveBase) (embed ((node3 n) * (node34 n)))
          rw [show left [-1,-1,-1,0] 1=[-1,0] by decide,show right [-1,-1,-1,0] 1=[0,0] by decide]
          rw [sound3 hn H, sound34 hn H, eval_embed]
        · change P (left [-1,-1,-1,0] 2) * P (right [-1,-1,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node28 n))
          rw [show left [-1,-1,-1,0] 2=[-1,-1,0] by decide,show right [-1,-1,-1,0] 2=[1] by decide]
          rw [sound28 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node164 (x : ℝ) : Row := rowRule x [-1,-1,0,-1,0] 0 (node161 x) ![(scale (node0 x) (node162 x)), (scale (node3 x) (node115 x)), (scale (node34 x) (node129 x)), (scale (node32 x) (node163 x))]
private theorem sound164 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0,-1,0] = (eval (P threeBase) (P fiveBase) (node164 n)) := by
  calc
    P [0,-1,0,-1,0] = _ := (congrArg P (by decide : [0,-1,0,-1,0] = bump [-1,-1,0,-1,0] 0)).trans (H.raise [-1,-1,0,-1,0] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node164, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [-1,-1,0,-1,0] 0)
      · exact (sound161 hn H)
      · funext j
        fin_cases j
        · change P (left [-1,-1,0,-1,0] 0) * P (right [-1,-1,0,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node0 n) (node162 n))
          rw [show left [-1,-1,0,-1,0] 0=[0] by decide,show right [-1,-1,0,-1,0] 0=[0,0,-1,0] by decide]
          rw [sound0 hn H, sound162 hn H, eval_scale]
        · change P (left [-1,-1,0,-1,0] 1) * P (right [-1,-1,0,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node3 n) (node115 n))
          rw [show left [-1,-1,0,-1,0] 1=[-1,0] by decide,show right [-1,-1,0,-1,0] 1=[1,-1,0] by decide]
          rw [sound3 hn H, sound115 hn H, eval_scale]
        · change P (left [-1,-1,0,-1,0] 2) * P (right [-1,-1,0,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node129 n))
          rw [show left [-1,-1,0,-1,0] 2=[-1,-1,1] by decide,show right [-1,-1,0,-1,0] 2=[0,0] by decide]
          rw [sound129 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [-1,-1,0,-1,0] 3) * P (right [-1,-1,0,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node163 n))
          rw [show left [-1,-1,0,-1,0] 3=[-1,-1,0,0] by decide,show right [-1,-1,0,-1,0] 3=[1] by decide]
          rw [sound163 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node165 (x : ℝ) : Row := rowRule x [0,-1,0,-1,0] 4 (node164 x) ![(scale (node32 x) (node162 x)), (scale (node34 x) (node115 x)), (scale (node34 x) (node43 x)), (scale (node32 x) (node130 x))]
private theorem sound165 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,0,-1,1] = (eval (P threeBase) (P fiveBase) (node165 n)) := by
  calc
    P [0,-1,0,-1,1] = _ := (congrArg P (by decide : [0,-1,0,-1,1] = bump [0,-1,0,-1,0] 4)).trans (H.raise [0,-1,0,-1,0] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node165, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,-1,0] 4)
      · exact (sound164 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,0,-1,0] 0) * P (right [0,-1,0,-1,0] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node162 n))
          rw [show left [0,-1,0,-1,0] 0=[1] by decide,show right [0,-1,0,-1,0] 0=[0,0,-1,0] by decide]
          rw [sound32 hn H, sound162 hn H, eval_scale]
        · change P (left [0,-1,0,-1,0] 1) * P (right [0,-1,0,-1,0] 1) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node115 n))
          rw [show left [0,-1,0,-1,0] 1=[0,0] by decide,show right [0,-1,0,-1,0] 1=[1,-1,0] by decide]
          rw [sound34 hn H, sound115 hn H, eval_scale]
        · change P (left [0,-1,0,-1,0] 2) * P (right [0,-1,0,-1,0] 2) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node43 n))
          rw [show left [0,-1,0,-1,0] 2=[0,-1,1] by decide,show right [0,-1,0,-1,0] 2=[0,0] by decide]
          rw [sound43 hn H, sound34 hn H, eval_scale]; ring
        · change P (left [0,-1,0,-1,0] 3) * P (right [0,-1,0,-1,0] 3) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node130 n))
          rw [show left [0,-1,0,-1,0] 3=[0,-1,0,0] by decide,show right [0,-1,0,-1,0] 3=[1] by decide]
          rw [sound130 hn H, sound32 hn H, eval_scale]; ring

noncomputable def node166 (x : ℝ) : Row := rowRule x [0,-1,0,-1,1] 2 (node165 x) ![(scale (node32 x) (node116 x)), (scale (node34 x) (node45 x)), (scale (node35 x) (node43 x)), (scale (node44 x) (node130 x))]
private theorem sound166 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,1,-1,1] = (eval (P threeBase) (P fiveBase) (node166 n)) := by
  calc
    P [0,-1,1,-1,1] = _ := (congrArg P (by decide : [0,-1,1,-1,1] = bump [0,-1,0,-1,1] 2)).trans (H.raise [0,-1,0,-1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node166, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,0,-1,1] 2)
      · exact (sound165 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,0,-1,1] 0) * P (right [0,-1,0,-1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node116 n))
          rw [show left [0,-1,0,-1,1] 0=[1] by decide,show right [0,-1,0,-1,1] 0=[0,0,-1,1] by decide]
          rw [sound32 hn H, sound116 hn H, eval_scale]
        · change P (left [0,-1,0,-1,1] 1) * P (right [0,-1,0,-1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node45 n))
          rw [show left [0,-1,0,-1,1] 1=[0,0] by decide,show right [0,-1,0,-1,1] 1=[1,-1,1] by decide]
          rw [sound34 hn H, sound45 hn H, eval_scale]
        · change P (left [0,-1,0,-1,1] 2) * P (right [0,-1,0,-1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node43 n))
          rw [show left [0,-1,0,-1,1] 2=[0,-1,1] by decide,show right [0,-1,0,-1,1] 2=[0,1] by decide]
          rw [sound43 hn H, sound35 hn H, eval_scale]; ring
        · change P (left [0,-1,0,-1,1] 3) * P (right [0,-1,0,-1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node130 n))
          rw [show left [0,-1,0,-1,1] 3=[0,-1,0,0] by decide,show right [0,-1,0,-1,1] 3=[2] by decide]
          rw [sound130 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node167 (x : ℝ) : Row := rowRule x [1,-1,1] 2 (node45 x) ![(embed ((node44 x) * (node35 x))), (embed ((node37 x) * (node44 x)))]
private theorem sound167 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,2] = (eval (P threeBase) (P fiveBase) (node167 n)) := by
  calc
    P [1,-1,2] = _ := (congrArg P (by decide : [1,-1,2] = bump [1,-1,1] 2)).trans (H.raise [1,-1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node167, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,-1,1] 2)
      · exact (sound45 hn H)
      · funext j
        fin_cases j
        · change P (left [1,-1,1] 0) * P (right [1,-1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node35 n)))
          rw [show left [1,-1,1] 0=[2] by decide,show right [1,-1,1] 0=[0,1] by decide]
          rw [sound44 hn H, sound35 hn H, eval_embed]
        · change P (left [1,-1,1] 1) * P (right [1,-1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node37 n) * (node44 n)))
          rw [show left [1,-1,1] 1=[1,0] by decide,show right [1,-1,1] 1=[2] by decide]
          rw [sound37 hn H, sound44 hn H, eval_embed]

noncomputable def node168 (x : ℝ) : Row := (node167 x)
private theorem sound168 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,-1,1] = (eval (P threeBase) (P fiveBase) (node168 n)) := by
  exact (H.reverse [2,-1,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound167 hn H)

noncomputable def node169 (x : ℝ) : Row := rowRule x [0,-1,1] 2 (node43 x) ![(embed ((node32 x) * (node35 x))), (embed ((node34 x) * (node44 x)))]
private theorem sound169 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,-1,2] = (eval (P threeBase) (P fiveBase) (node169 n)) := by
  calc
    P [0,-1,2] = _ := (congrArg P (by decide : [0,-1,2] = bump [0,-1,1] 2)).trans (H.raise [0,-1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node169, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,1] 2)
      · exact (sound43 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,1] 0) * P (right [0,-1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node35 n)))
          rw [show left [0,-1,1] 0=[1] by decide,show right [0,-1,1] 0=[0,1] by decide]
          rw [sound32 hn H, sound35 hn H, eval_embed]
        · change P (left [0,-1,1] 1) * P (right [0,-1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node34 n) * (node44 n)))
          rw [show left [0,-1,1] 1=[0,0] by decide,show right [0,-1,1] 1=[2] by decide]
          rw [sound34 hn H, sound44 hn H, eval_embed]

noncomputable def node170 (x : ℝ) : Row := rowRule x [0,-1,1,-1,1] 0 (node166 x) ![(scale (node32 x) (node122 x)), (scale (node34 x) (node168 x)), (scale (node35 x) (node169 x)), (scale (node44 x) (node120 x))]
private theorem sound170 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,-1,1,-1,1] = (eval (P threeBase) (P fiveBase) (node170 n)) := by
  calc
    P [1,-1,1,-1,1] = _ := (congrArg P (by decide : [1,-1,1,-1,1] = bump [0,-1,1,-1,1] 0)).trans (H.raise [0,-1,1,-1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node170, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,-1,1,-1,1] 0)
      · exact (sound166 hn H)
      · funext j
        fin_cases j
        · change P (left [0,-1,1,-1,1] 0) * P (right [0,-1,1,-1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node122 n))
          rw [show left [0,-1,1,-1,1] 0=[1] by decide,show right [0,-1,1,-1,1] 0=[0,1,-1,1] by decide]
          rw [sound32 hn H, sound122 hn H, eval_scale]
        · change P (left [0,-1,1,-1,1] 1) * P (right [0,-1,1,-1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node34 n) (node168 n))
          rw [show left [0,-1,1,-1,1] 1=[0,0] by decide,show right [0,-1,1,-1,1] 1=[2,-1,1] by decide]
          rw [sound34 hn H, sound168 hn H, eval_scale]
        · change P (left [0,-1,1,-1,1] 2) * P (right [0,-1,1,-1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node169 n))
          rw [show left [0,-1,1,-1,1] 2=[0,-1,2] by decide,show right [0,-1,1,-1,1] 2=[0,1] by decide]
          rw [sound169 hn H, sound35 hn H, eval_scale]; ring
        · change P (left [0,-1,1,-1,1] 3) * P (right [0,-1,1,-1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node120 n))
          rw [show left [0,-1,1,-1,1] 3=[0,-1,1,0] by decide,show right [0,-1,1,-1,1] 3=[2] by decide]
          rw [sound120 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node171 (x : ℝ) : Row := rowRule x [0,0,-1,0,1] 0 (node149 x) ![(scale (node32 x) (node124 x)), (scale (node35 x) (node40 x)), (scale (node123 x) (node39 x)), (scale (node44 x) (node116 x))]
private theorem sound171 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,-1,0,1] = (eval (P threeBase) (P fiveBase) (node171 n)) := by
  calc
    P [1,0,-1,0,1] = _ := (congrArg P (by decide : [1,0,-1,0,1] = bump [0,0,-1,0,1] 0)).trans (H.raise [0,0,-1,0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node171, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,-1,0,1] 0)
      · exact (sound149 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,-1,0,1] 0) * P (right [0,0,-1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node124 n))
          rw [show left [0,0,-1,0,1] 0=[1] by decide,show right [0,0,-1,0,1] 0=[1,-1,0,1] by decide]
          rw [sound32 hn H, sound124 hn H, eval_scale]
        · change P (left [0,0,-1,0,1] 1) * P (right [0,0,-1,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node40 n))
          rw [show left [0,0,-1,0,1] 1=[0,1] by decide,show right [0,0,-1,0,1] 1=[0,0,1] by decide]
          rw [sound35 hn H, sound40 hn H, eval_scale]
        · change P (left [0,0,-1,0,1] 2) * P (right [0,0,-1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node39 n))
          rw [show left [0,0,-1,0,1] 2=[0,0,0] by decide,show right [0,0,-1,0,1] 2=[1,1] by decide]
          rw [sound39 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [0,0,-1,0,1] 3) * P (right [0,0,-1,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node116 n))
          rw [show left [0,0,-1,0,1] 3=[0,0,-1,1] by decide,show right [0,0,-1,0,1] 3=[2] by decide]
          rw [sound116 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node172 (x : ℝ) : ℝ := rule x [1,1] 1 0 ![(node44 x) * (node44 x)]
private theorem sound172 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2] = (node172 n) := by
  calc
    P [1,2] = _ := (congrArg P (by decide : [1,2] = bump [1,1] 1)).trans (H.raise [1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node172]
      apply congrArg₂ (rule (n:ℝ) [1,1] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [1,1] 0) * P (right [1,1] 0) = (node44 n) * (node44 n)
          rw [show left [1,1] 0=[2] by decide,show right [1,1] 0=[2] by decide]
          rw [sound44 hn H]

noncomputable def node173 (x : ℝ) : Row := rowRule x [0,0,1] 1 (node40 x) ![(embed ((node32 x) * (node123 x))), (embed ((node35 x) * (node44 x)))]
private theorem sound173 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,1] = (eval (P threeBase) (P fiveBase) (node173 n)) := by
  calc
    P [0,1,1] = _ := (congrArg P (by decide : [0,1,1] = bump [0,0,1] 1)).trans (H.raise [0,0,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node173, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1] 1)
      · exact (sound40 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,1] 0) * P (right [0,0,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node123 n)))
          rw [show left [0,0,1] 0=[1] by decide,show right [0,0,1] 0=[1,1] by decide]
          rw [sound32 hn H, sound123 hn H, eval_embed]
        · change P (left [0,0,1] 1) * P (right [0,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node44 n)))
          rw [show left [0,0,1] 1=[0,1] by decide,show right [0,0,1] 1=[2] by decide]
          rw [sound35 hn H, sound44 hn H, eval_embed]

noncomputable def node174 (x : ℝ) : ℝ := (node172 x)
private theorem sound174 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1] = (node174 n) := by
  exact (H.reverse [2,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound172 hn H)

noncomputable def node175 (x : ℝ) : Row := rowRule x [0,1,1] 0 (node173 x) ![(embed ((node32 x) * (node174 x))), (embed ((node153 x) * (node44 x)))]
private theorem sound175 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1] = (eval (P threeBase) (P fiveBase) (node175 n)) := by
  calc
    P [1,1,1] = _ := (congrArg P (by decide : [1,1,1] = bump [0,1,1] 0)).trans (H.raise [0,1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node175, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1] 0)
      · exact (sound173 hn H)
      · funext j
        fin_cases j
        · change P (left [0,1,1] 0) * P (right [0,1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node174 n)))
          rw [show left [0,1,1] 0=[1] by decide,show right [0,1,1] 0=[2,1] by decide]
          rw [sound32 hn H, sound174 hn H, eval_embed]
        · change P (left [0,1,1] 1) * P (right [0,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node44 n)))
          rw [show left [0,1,1] 1=[0,2] by decide,show right [0,1,1] 1=[2] by decide]
          rw [sound153 hn H, sound44 hn H, eval_embed]

noncomputable def node176 (x : ℝ) : Row := rowRule x [1,1,1] 2 (node175 x) ![(embed ((node44 x) * (node174 x))), (embed ((node172 x) * (node44 x)))]
private theorem sound176 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2] = (eval (P threeBase) (P fiveBase) (node176 n)) := by
  calc
    P [1,1,2] = _ := (congrArg P (by decide : [1,1,2] = bump [1,1,1] 2)).trans (H.raise [1,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node176, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1] 2)
      · exact (sound175 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1] 0) * P (right [1,1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node174 n)))
          rw [show left [1,1,1] 0=[2] by decide,show right [1,1,1] 0=[2,1] by decide]
          rw [sound44 hn H, sound174 hn H, eval_embed]
        · change P (left [1,1,1] 1) * P (right [1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node44 n)))
          rw [show left [1,1,1] 1=[1,2] by decide,show right [1,1,1] 1=[2] by decide]
          rw [sound172 hn H, sound44 hn H, eval_embed]

noncomputable def node177 (x : ℝ) : Row := rowRule x [1,1,1] 1 (node175 x) ![(embed ((node44 x) * (node174 x))), (embed ((node172 x) * (node44 x)))]
private theorem sound177 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,1] = (eval (P threeBase) (P fiveBase) (node177 n)) := by
  calc
    P [1,2,1] = _ := (congrArg P (by decide : [1,2,1] = bump [1,1,1] 1)).trans (H.raise [1,1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node177, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1] 1)
      · exact (sound175 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1] 0) * P (right [1,1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node174 n)))
          rw [show left [1,1,1] 0=[2] by decide,show right [1,1,1] 0=[2,1] by decide]
          rw [sound44 hn H, sound174 hn H, eval_embed]
        · change P (left [1,1,1] 1) * P (right [1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node44 n)))
          rw [show left [1,1,1] 1=[1,2] by decide,show right [1,1,1] 1=[2] by decide]
          rw [sound172 hn H, sound44 hn H, eval_embed]

noncomputable def node178 (x : ℝ) : Row := rowRule x [1,0,1] 2 (node159 x) ![(embed ((node44 x) * (node123 x))), (embed ((node123 x) * (node44 x)))]
private theorem sound178 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,2] = (eval (P threeBase) (P fiveBase) (node178 n)) := by
  calc
    P [1,0,2] = _ := (congrArg P (by decide : [1,0,2] = bump [1,0,1] 2)).trans (H.raise [1,0,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node178, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1] 2)
      · exact (sound159 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,1] 0) * P (right [1,0,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node123 n)))
          rw [show left [1,0,1] 0=[2] by decide,show right [1,0,1] 0=[1,1] by decide]
          rw [sound44 hn H, sound123 hn H, eval_embed]
        · change P (left [1,0,1] 1) * P (right [1,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node123 n) * (node44 n)))
          rw [show left [1,0,1] 1=[1,1] by decide,show right [1,0,1] 1=[2] by decide]
          rw [sound123 hn H, sound44 hn H, eval_embed]

noncomputable def node179 (x : ℝ) : ℝ := single x (3)
private theorem sound179 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3] = (node179 n) := by
  exact H.one (3) (by omega)

noncomputable def node180 (x : ℝ) : Row := rowRule x [1,0,2] 0 (node178 x) ![(embed ((node44 x) * (node172 x))), (embed ((node123 x) * (node179 x)))]
private theorem sound180 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,2] = (eval (P threeBase) (P fiveBase) (node180 n)) := by
  calc
    P [2,0,2] = _ := (congrArg P (by decide : [2,0,2] = bump [1,0,2] 0)).trans (H.raise [1,0,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node180, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,2] 0)
      · exact (sound178 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,2] 0) * P (right [1,0,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node172 n)))
          rw [show left [1,0,2] 0=[2] by decide,show right [1,0,2] 0=[1,2] by decide]
          rw [sound44 hn H, sound172 hn H, eval_embed]
        · change P (left [1,0,2] 1) * P (right [1,0,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node123 n) * (node179 n)))
          rw [show left [1,0,2] 1=[1,1] by decide,show right [1,0,2] 1=[3] by decide]
          rw [sound123 hn H, sound179 hn H, eval_embed]

noncomputable def node181 (x : ℝ) : Row := (node176 x)
private theorem sound181 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,1] = (eval (P threeBase) (P fiveBase) (node181 n)) := by
  exact (H.reverse [2,1,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound176 hn H)

noncomputable def node182 (x : ℝ) : Row := rowRule x [0,1,1] 2 (node173 x) ![(embed ((node32 x) * (node174 x))), (embed ((node153 x) * (node44 x)))]
private theorem sound182 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,2] = (eval (P threeBase) (P fiveBase) (node182 n)) := by
  calc
    P [0,1,2] = _ := (congrArg P (by decide : [0,1,2] = bump [0,1,1] 2)).trans (H.raise [0,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node182, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1] 2)
      · exact (sound173 hn H)
      · funext j
        fin_cases j
        · change P (left [0,1,1] 0) * P (right [0,1,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node174 n)))
          rw [show left [0,1,1] 0=[1] by decide,show right [0,1,1] 0=[2,1] by decide]
          rw [sound32 hn H, sound174 hn H, eval_embed]
        · change P (left [0,1,1] 1) * P (right [0,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node44 n)))
          rw [show left [0,1,1] 1=[0,2] by decide,show right [0,1,1] 1=[2] by decide]
          rw [sound153 hn H, sound44 hn H, eval_embed]

noncomputable def node183 (x : ℝ) : Row := rowRule x [0,1,1,1] 3 (embed 0) ![(scale (node32 x) (node181 x)), (embed ((node153 x) * (node174 x))), (scale (node44 x) (node182 x))]
private theorem sound183 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,1,2] = (eval (P threeBase) (P fiveBase) (node183 n)) := by
  calc
    P [0,1,1,2] = _ := (congrArg P (by decide : [0,1,1,2] = bump [0,1,1,1] 3)).trans (H.raise [0,1,1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node183, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,1,1,1] 0) * P (right [0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node181 n))
          rw [show left [0,1,1,1] 0=[1] by decide,show right [0,1,1,1] 0=[2,1,1] by decide]
          rw [sound32 hn H, sound181 hn H, eval_scale]
        · change P (left [0,1,1,1] 1) * P (right [0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node174 n)))
          rw [show left [0,1,1,1] 1=[0,2] by decide,show right [0,1,1,1] 1=[2,1] by decide]
          rw [sound153 hn H, sound174 hn H, eval_embed]
        · change P (left [0,1,1,1] 2) * P (right [0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node182 n))
          rw [show left [0,1,1,1] 2=[0,1,2] by decide,show right [0,1,1,1] 2=[2] by decide]
          rw [sound182 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node184 (x : ℝ) : Row := rowRule x [0,1,1,1] 2 (embed 0) ![(scale (node32 x) (node181 x)), (embed ((node153 x) * (node174 x))), (scale (node44 x) (node182 x))]
private theorem sound184 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,2,1] = (eval (P threeBase) (P fiveBase) (node184 n)) := by
  calc
    P [0,1,2,1] = _ := (congrArg P (by decide : [0,1,2,1] = bump [0,1,1,1] 2)).trans (H.raise [0,1,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node184, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1,1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,1,1,1] 0) * P (right [0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node181 n))
          rw [show left [0,1,1,1] 0=[1] by decide,show right [0,1,1,1] 0=[2,1,1] by decide]
          rw [sound32 hn H, sound181 hn H, eval_scale]
        · change P (left [0,1,1,1] 1) * P (right [0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node174 n)))
          rw [show left [0,1,1,1] 1=[0,2] by decide,show right [0,1,1,1] 1=[2,1] by decide]
          rw [sound153 hn H, sound174 hn H, eval_embed]
        · change P (left [0,1,1,1] 2) * P (right [0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node182 n))
          rw [show left [0,1,1,1] 2=[0,1,2] by decide,show right [0,1,1,1] 2=[2] by decide]
          rw [sound182 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node185 (x : ℝ) : Row := rowRule x [0,1,1,1] 1 (embed 0) ![(scale (node32 x) (node181 x)), (embed ((node153 x) * (node174 x))), (scale (node44 x) (node182 x))]
private theorem sound185 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,2,1,1] = (eval (P threeBase) (P fiveBase) (node185 n)) := by
  calc
    P [0,2,1,1] = _ := (congrArg P (by decide : [0,2,1,1] = bump [0,1,1,1] 1)).trans (H.raise [0,1,1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node185, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1,1] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,1,1,1] 0) * P (right [0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node181 n))
          rw [show left [0,1,1,1] 0=[1] by decide,show right [0,1,1,1] 0=[2,1,1] by decide]
          rw [sound32 hn H, sound181 hn H, eval_scale]
        · change P (left [0,1,1,1] 1) * P (right [0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node174 n)))
          rw [show left [0,1,1,1] 1=[0,2] by decide,show right [0,1,1,1] 1=[2,1] by decide]
          rw [sound153 hn H, sound174 hn H, eval_embed]
        · change P (left [0,1,1,1] 2) * P (right [0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node182 n))
          rw [show left [0,1,1,1] 2=[0,1,2] by decide,show right [0,1,1,1] 2=[2] by decide]
          rw [sound182 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node186 (x : ℝ) : Row := (node178 x)
private theorem sound186 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,1] = (eval (P threeBase) (P fiveBase) (node186 n)) := by
  exact (H.reverse [2,0,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound178 hn H)

noncomputable def node187 (x : ℝ) : Row := rowRule x [1,1,0,1] 3 (embed 0) ![(scale (node44 x) (node186 x)), (embed ((node172 x) * (node123 x))), (scale (node44 x) (node175 x))]
private theorem sound187 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,0,2] = (eval (P threeBase) (P fiveBase) (node187 n)) := by
  calc
    P [1,1,0,2] = _ := (congrArg P (by decide : [1,1,0,2] = bump [1,1,0,1] 3)).trans (H.raise [1,1,0,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node187, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,0,1] 0) * P (right [1,1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node186 n))
          rw [show left [1,1,0,1] 0=[2] by decide,show right [1,1,0,1] 0=[2,0,1] by decide]
          rw [sound44 hn H, sound186 hn H, eval_scale]
        · change P (left [1,1,0,1] 1) * P (right [1,1,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node123 n)))
          rw [show left [1,1,0,1] 1=[1,2] by decide,show right [1,1,0,1] 1=[1,1] by decide]
          rw [sound172 hn H, sound123 hn H, eval_embed]
        · change P (left [1,1,0,1] 2) * P (right [1,1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node175 n))
          rw [show left [1,1,0,1] 2=[1,1,1] by decide,show right [1,1,0,1] 2=[2] by decide]
          rw [sound175 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node188 (x : ℝ) : Row := rowRule x [0,1,1,1] 0 (embed 0) ![(scale (node32 x) (node181 x)), (embed ((node153 x) * (node174 x))), (scale (node44 x) (node182 x))]
private theorem sound188 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,1] = (eval (P threeBase) (P fiveBase) (node188 n)) := by
  calc
    P [1,1,1,1] = _ := (congrArg P (by decide : [1,1,1,1] = bump [0,1,1,1] 0)).trans (H.raise [0,1,1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node188, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1,1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,1,1,1] 0) * P (right [0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node181 n))
          rw [show left [0,1,1,1] 0=[1] by decide,show right [0,1,1,1] 0=[2,1,1] by decide]
          rw [sound32 hn H, sound181 hn H, eval_scale]
        · change P (left [0,1,1,1] 1) * P (right [0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node174 n)))
          rw [show left [0,1,1,1] 1=[0,2] by decide,show right [0,1,1,1] 1=[2,1] by decide]
          rw [sound153 hn H, sound174 hn H, eval_embed]
        · change P (left [0,1,1,1] 2) * P (right [0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node182 n))
          rw [show left [0,1,1,1] 2=[0,1,2] by decide,show right [0,1,1,1] 2=[2] by decide]
          rw [sound182 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node189 (x : ℝ) : Row := rowRule x [1,1,1,1] 3 (embed 0) ![(scale (node44 x) (node181 x)), (embed ((node172 x) * (node174 x))), (scale (node44 x) (node176 x))]
private theorem sound189 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,2] = (eval (P threeBase) (P fiveBase) (node189 n)) := by
  calc
    P [1,1,1,2] = _ := (congrArg P (by decide : [1,1,1,2] = bump [1,1,1,1] 3)).trans (H.raise [1,1,1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node189, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,1,1] 0) * P (right [1,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node181 n))
          rw [show left [1,1,1,1] 0=[2] by decide,show right [1,1,1,1] 0=[2,1,1] by decide]
          rw [sound44 hn H, sound181 hn H, eval_scale]
        · change P (left [1,1,1,1] 1) * P (right [1,1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node174 n)))
          rw [show left [1,1,1,1] 1=[1,2] by decide,show right [1,1,1,1] 1=[2,1] by decide]
          rw [sound172 hn H, sound174 hn H, eval_embed]
        · change P (left [1,1,1,1] 2) * P (right [1,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node176 n))
          rw [show left [1,1,1,1] 2=[1,1,2] by decide,show right [1,1,1,1] 2=[2] by decide]
          rw [sound176 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node190 (x : ℝ) : Row := rowRule x [1,1,1,1] 2 (embed 0) ![(scale (node44 x) (node181 x)), (embed ((node172 x) * (node174 x))), (scale (node44 x) (node176 x))]
private theorem sound190 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,1] = (eval (P threeBase) (P fiveBase) (node190 n)) := by
  calc
    P [1,1,2,1] = _ := (congrArg P (by decide : [1,1,2,1] = bump [1,1,1,1] 2)).trans (H.raise [1,1,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node190, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,1,1] 0) * P (right [1,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node181 n))
          rw [show left [1,1,1,1] 0=[2] by decide,show right [1,1,1,1] 0=[2,1,1] by decide]
          rw [sound44 hn H, sound181 hn H, eval_scale]
        · change P (left [1,1,1,1] 1) * P (right [1,1,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node174 n)))
          rw [show left [1,1,1,1] 1=[1,2] by decide,show right [1,1,1,1] 1=[2,1] by decide]
          rw [sound172 hn H, sound174 hn H, eval_embed]
        · change P (left [1,1,1,1] 2) * P (right [1,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node176 n))
          rw [show left [1,1,1,1] 2=[1,1,2] by decide,show right [1,1,1,1] 2=[2] by decide]
          rw [sound176 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node191 (x : ℝ) : Row := rowRule x [1,0,1,1] 2 (embed 0) ![(scale (node44 x) (node175 x)), (embed ((node123 x) * (node174 x))), (scale (node44 x) (node178 x))]
private theorem sound191 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,2,1] = (eval (P threeBase) (P fiveBase) (node191 n)) := by
  calc
    P [1,0,2,1] = _ := (congrArg P (by decide : [1,0,2,1] = bump [1,0,1,1] 2)).trans (H.raise [1,0,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node191, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,0,1,1] 0) * P (right [1,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node175 n))
          rw [show left [1,0,1,1] 0=[2] by decide,show right [1,0,1,1] 0=[1,1,1] by decide]
          rw [sound44 hn H, sound175 hn H, eval_scale]
        · change P (left [1,0,1,1] 1) * P (right [1,0,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node123 n) * (node174 n)))
          rw [show left [1,0,1,1] 1=[1,1] by decide,show right [1,0,1,1] 1=[2,1] by decide]
          rw [sound123 hn H, sound174 hn H, eval_embed]
        · change P (left [1,0,1,1] 2) * P (right [1,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node178 n))
          rw [show left [1,0,1,1] 2=[1,0,2] by decide,show right [1,0,1,1] 2=[2] by decide]
          rw [sound178 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node192 (x : ℝ) : Row := (node191 x)
private theorem sound192 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,0,1] = (eval (P threeBase) (P fiveBase) (node192 n)) := by
  exact (H.reverse [1,2,0,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound191 hn H)

noncomputable def node193 (x : ℝ) : Row := rowRule x [1,1,0,2] 1 (embed 0) ![(scale (node44 x) (node180 x)), (embed ((node172 x) * (node172 x))), (scale (node179 x) (node175 x))]
private theorem sound193 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,0,2] = (eval (P threeBase) (P fiveBase) (node193 n)) := by
  calc
    P [1,2,0,2] = _ := (congrArg P (by decide : [1,2,0,2] = bump [1,1,0,2] 1)).trans (H.raise [1,1,0,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node193, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,2] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,0,2] 0) * P (right [1,1,0,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node180 n))
          rw [show left [1,1,0,2] 0=[2] by decide,show right [1,1,0,2] 0=[2,0,2] by decide]
          rw [sound44 hn H, sound180 hn H, eval_scale]
        · change P (left [1,1,0,2] 1) * P (right [1,1,0,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node172 n)))
          rw [show left [1,1,0,2] 1=[1,2] by decide,show right [1,1,0,2] 1=[1,2] by decide]
          rw [sound172 hn H, eval_embed]
        · change P (left [1,1,0,2] 2) * P (right [1,1,0,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node175 n))
          rw [show left [1,1,0,2] 2=[1,1,1] by decide,show right [1,1,0,2] 2=[3] by decide]
          rw [sound175 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node194 (x : ℝ) : ℝ := rule x [1,2] 0 0 ![(node44 x) * (node179 x)]
private theorem sound194 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2] = (node194 n) := by
  calc
    P [2,2] = _ := (congrArg P (by decide : [2,2] = bump [1,2] 0)).trans (H.raise [1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node194]
      apply congrArg₂ (rule (n:ℝ) [1,2] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [1,2] 0) * P (right [1,2] 0) = (node44 n) * (node179 n)
          rw [show left [1,2] 0=[2] by decide,show right [1,2] 0=[3] by decide]
          rw [sound44 hn H, sound179 hn H]

noncomputable def node195 (x : ℝ) : Row := rowRule x [1,0,1,2] 0 (embed 0) ![(scale (node44 x) (node176 x)), (embed ((node123 x) * (node194 x))), (scale (node179 x) (node178 x))]
private theorem sound195 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,1,2] = (eval (P threeBase) (P fiveBase) (node195 n)) := by
  calc
    P [2,0,1,2] = _ := (congrArg P (by decide : [2,0,1,2] = bump [1,0,1,2] 0)).trans (H.raise [1,0,1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node195, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,2] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,0,1,2] 0) * P (right [1,0,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node176 n))
          rw [show left [1,0,1,2] 0=[2] by decide,show right [1,0,1,2] 0=[1,1,2] by decide]
          rw [sound44 hn H, sound176 hn H, eval_scale]
        · change P (left [1,0,1,2] 1) * P (right [1,0,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node123 n) * (node194 n)))
          rw [show left [1,0,1,2] 1=[1,1] by decide,show right [1,0,1,2] 1=[2,2] by decide]
          rw [sound123 hn H, sound194 hn H, eval_embed]
        · change P (left [1,0,1,2] 2) * P (right [1,0,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node178 n))
          rw [show left [1,0,1,2] 2=[1,0,2] by decide,show right [1,0,1,2] 2=[3] by decide]
          rw [sound178 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node196 (x : ℝ) : Row := rowRule x [1,0,1,1] 3 (embed 0) ![(scale (node44 x) (node175 x)), (embed ((node123 x) * (node174 x))), (scale (node44 x) (node178 x))]
private theorem sound196 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1,2] = (eval (P threeBase) (P fiveBase) (node196 n)) := by
  calc
    P [1,0,1,2] = _ := (congrArg P (by decide : [1,0,1,2] = bump [1,0,1,1] 3)).trans (H.raise [1,0,1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node196, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,0,1,1] 0) * P (right [1,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node175 n))
          rw [show left [1,0,1,1] 0=[2] by decide,show right [1,0,1,1] 0=[1,1,1] by decide]
          rw [sound44 hn H, sound175 hn H, eval_scale]
        · change P (left [1,0,1,1] 1) * P (right [1,0,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node123 n) * (node174 n)))
          rw [show left [1,0,1,1] 1=[1,1] by decide,show right [1,0,1,1] 1=[2,1] by decide]
          rw [sound123 hn H, sound174 hn H, eval_embed]
        · change P (left [1,0,1,1] 2) * P (right [1,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node178 n))
          rw [show left [1,0,1,1] 2=[1,0,2] by decide,show right [1,0,1,1] 2=[2] by decide]
          rw [sound178 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node197 (x : ℝ) : Row := (node196 x)
private theorem sound197 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,0,1] = (eval (P threeBase) (P fiveBase) (node197 n)) := by
  exact (H.reverse [2,1,0,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound196 hn H)

noncomputable def node198 (x : ℝ) : Row := rowRule x [0,0,0,1] 0 (embed 0) ![(scale (node32 x) (node159 x)), (embed ((node35 x) * (node123 x))), (scale (node44 x) (node40 x))]
private theorem sound198 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,0,1] = (eval (P threeBase) (P fiveBase) (node198 n)) := by
  calc
    P [1,0,0,1] = _ := (congrArg P (by decide : [1,0,0,1] = bump [0,0,0,1] 0)).trans (H.raise [0,0,0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node198, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,0,1] 0) * P (right [0,0,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node159 n))
          rw [show left [0,0,0,1] 0=[1] by decide,show right [0,0,0,1] 0=[1,0,1] by decide]
          rw [sound32 hn H, sound159 hn H, eval_scale]
        · change P (left [0,0,0,1] 1) * P (right [0,0,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node123 n)))
          rw [show left [0,0,0,1] 1=[0,1] by decide,show right [0,0,0,1] 1=[1,1] by decide]
          rw [sound35 hn H, sound123 hn H, eval_embed]
        · change P (left [0,0,0,1] 2) * P (right [0,0,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node40 n))
          rw [show left [0,0,0,1] 2=[0,0,1] by decide,show right [0,0,0,1] 2=[2] by decide]
          rw [sound40 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node199 (x : ℝ) : Row := rowRule x [0,0,0,0,1] 3 (node137 x) ![(scale (node32 x) (node198 x)), (scale (node35 x) (node159 x)), (scale (node123 x) (node40 x)), (scale (node44 x) (node118 x))]
private theorem sound199 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,1,1] = (eval (P threeBase) (P fiveBase) (node199 n)) := by
  calc
    P [0,0,0,1,1] = _ := (congrArg P (by decide : [0,0,0,1,1] = bump [0,0,0,0,1] 3)).trans (H.raise [0,0,0,0,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node199, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0,1] 3)
      · exact (sound137 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,0,1] 0) * P (right [0,0,0,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node198 n))
          rw [show left [0,0,0,0,1] 0=[1] by decide,show right [0,0,0,0,1] 0=[1,0,0,1] by decide]
          rw [sound32 hn H, sound198 hn H, eval_scale]
        · change P (left [0,0,0,0,1] 1) * P (right [0,0,0,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node159 n))
          rw [show left [0,0,0,0,1] 1=[0,1] by decide,show right [0,0,0,0,1] 1=[1,0,1] by decide]
          rw [sound35 hn H, sound159 hn H, eval_scale]
        · change P (left [0,0,0,0,1] 2) * P (right [0,0,0,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node40 n))
          rw [show left [0,0,0,0,1] 2=[0,0,1] by decide,show right [0,0,0,0,1] 2=[1,1] by decide]
          rw [sound40 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [0,0,0,0,1] 3) * P (right [0,0,0,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node118 n))
          rw [show left [0,0,0,0,1] 3=[0,0,0,1] by decide,show right [0,0,0,0,1] 3=[2] by decide]
          rw [sound118 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node200 (x : ℝ) : Row := rowRule x [0,0,1] 2 (node40 x) ![(embed ((node32 x) * (node123 x))), (embed ((node35 x) * (node44 x)))]
private theorem sound200 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,2] = (eval (P threeBase) (P fiveBase) (node200 n)) := by
  calc
    P [0,0,2] = _ := (congrArg P (by decide : [0,0,2] = bump [0,0,1] 2)).trans (H.raise [0,0,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node200, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1] 2)
      · exact (sound40 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,1] 0) * P (right [0,0,1] 0) = eval (P threeBase) (P fiveBase) (embed ((node32 n) * (node123 n)))
          rw [show left [0,0,1] 0=[1] by decide,show right [0,0,1] 0=[1,1] by decide]
          rw [sound32 hn H, sound123 hn H, eval_embed]
        · change P (left [0,0,1] 1) * P (right [0,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node44 n)))
          rw [show left [0,0,1] 1=[0,1] by decide,show right [0,0,1] 1=[2] by decide]
          rw [sound35 hn H, sound44 hn H, eval_embed]

noncomputable def node201 (x : ℝ) : Row := rowRule x [0,0,1,1] 0 (embed 0) ![(scale (node32 x) (node175 x)), (embed ((node35 x) * (node174 x))), (scale (node44 x) (node200 x))]
private theorem sound201 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1,1] = (eval (P threeBase) (P fiveBase) (node201 n)) := by
  calc
    P [1,0,1,1] = _ := (congrArg P (by decide : [1,0,1,1] = bump [0,0,1,1] 0)).trans (H.raise [0,0,1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node201, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1,1] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,1,1] 0) * P (right [0,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node175 n))
          rw [show left [0,0,1,1] 0=[1] by decide,show right [0,0,1,1] 0=[1,1,1] by decide]
          rw [sound32 hn H, sound175 hn H, eval_scale]
        · change P (left [0,0,1,1] 1) * P (right [0,0,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node174 n)))
          rw [show left [0,0,1,1] 1=[0,1] by decide,show right [0,0,1,1] 1=[2,1] by decide]
          rw [sound35 hn H, sound174 hn H, eval_embed]
        · change P (left [0,0,1,1] 2) * P (right [0,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node200 n))
          rw [show left [0,0,1,1] 2=[0,0,2] by decide,show right [0,0,1,1] 2=[2] by decide]
          rw [sound200 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node202 (x : ℝ) : Row := rowRule x [0,0,0,1] 3 (embed 0) ![(scale (node32 x) (node159 x)), (embed ((node35 x) * (node123 x))), (scale (node44 x) (node40 x))]
private theorem sound202 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,0,2] = (eval (P threeBase) (P fiveBase) (node202 n)) := by
  calc
    P [0,0,0,2] = _ := (congrArg P (by decide : [0,0,0,2] = bump [0,0,0,1] 3)).trans (H.raise [0,0,0,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node202, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,0,1] 0) * P (right [0,0,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node159 n))
          rw [show left [0,0,0,1] 0=[1] by decide,show right [0,0,0,1] 0=[1,0,1] by decide]
          rw [sound32 hn H, sound159 hn H, eval_scale]
        · change P (left [0,0,0,1] 1) * P (right [0,0,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node123 n)))
          rw [show left [0,0,0,1] 1=[0,1] by decide,show right [0,0,0,1] 1=[1,1] by decide]
          rw [sound35 hn H, sound123 hn H, eval_embed]
        · change P (left [0,0,0,1] 2) * P (right [0,0,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node40 n))
          rw [show left [0,0,0,1] 2=[0,0,1] by decide,show right [0,0,0,1] 2=[2] by decide]
          rw [sound40 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node203 (x : ℝ) : Row := rowRule x [0,0,0,1,1] 2 (node199 x) ![(scale (node32 x) (node201 x)), (scale (node35 x) (node175 x)), (scale (node174 x) (node40 x)), (scale (node44 x) (node202 x))]
private theorem sound203 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,1,1] = (eval (P threeBase) (P fiveBase) (node203 n)) := by
  calc
    P [0,0,1,1,1] = _ := (congrArg P (by decide : [0,0,1,1,1] = bump [0,0,0,1,1] 2)).trans (H.raise [0,0,0,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node203, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,1,1] 2)
      · exact (sound199 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,1,1] 0) * P (right [0,0,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node201 n))
          rw [show left [0,0,0,1,1] 0=[1] by decide,show right [0,0,0,1,1] 0=[1,0,1,1] by decide]
          rw [sound32 hn H, sound201 hn H, eval_scale]
        · change P (left [0,0,0,1,1] 1) * P (right [0,0,0,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node175 n))
          rw [show left [0,0,0,1,1] 1=[0,1] by decide,show right [0,0,0,1,1] 1=[1,1,1] by decide]
          rw [sound35 hn H, sound175 hn H, eval_scale]
        · change P (left [0,0,0,1,1] 2) * P (right [0,0,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node40 n))
          rw [show left [0,0,0,1,1] 2=[0,0,1] by decide,show right [0,0,0,1,1] 2=[2,1] by decide]
          rw [sound40 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [0,0,0,1,1] 3) * P (right [0,0,0,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node202 n))
          rw [show left [0,0,0,1,1] 3=[0,0,0,2] by decide,show right [0,0,0,1,1] 3=[2] by decide]
          rw [sound202 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node204 (x : ℝ) : Row := rowRule x [0,0,1,1] 3 (embed 0) ![(scale (node32 x) (node175 x)), (embed ((node35 x) * (node174 x))), (scale (node44 x) (node200 x))]
private theorem sound204 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,2] = (eval (P threeBase) (P fiveBase) (node204 n)) := by
  calc
    P [0,0,1,2] = _ := (congrArg P (by decide : [0,0,1,2] = bump [0,0,1,1] 3)).trans (H.raise [0,0,1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node204, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,1,1] 0) * P (right [0,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node175 n))
          rw [show left [0,0,1,1] 0=[1] by decide,show right [0,0,1,1] 0=[1,1,1] by decide]
          rw [sound32 hn H, sound175 hn H, eval_scale]
        · change P (left [0,0,1,1] 1) * P (right [0,0,1,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node174 n)))
          rw [show left [0,0,1,1] 1=[0,1] by decide,show right [0,0,1,1] 1=[2,1] by decide]
          rw [sound35 hn H, sound174 hn H, eval_embed]
        · change P (left [0,0,1,1] 2) * P (right [0,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node200 n))
          rw [show left [0,0,1,1] 2=[0,0,2] by decide,show right [0,0,1,1] 2=[2] by decide]
          rw [sound200 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node205 (x : ℝ) : Row := rowRule x [0,0,1,1,1] 1 (node203 x) ![(scale (node32 x) (node188 x)), (scale (node35 x) (node181 x)), (scale (node174 x) (node200 x)), (scale (node44 x) (node204 x))]
private theorem sound205 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,1,1,1] = (eval (P threeBase) (P fiveBase) (node205 n)) := by
  calc
    P [0,1,1,1,1] = _ := (congrArg P (by decide : [0,1,1,1,1] = bump [0,0,1,1,1] 1)).trans (H.raise [0,0,1,1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node205, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1,1,1] 1)
      · exact (sound203 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,1,1,1] 0) * P (right [0,0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node188 n))
          rw [show left [0,0,1,1,1] 0=[1] by decide,show right [0,0,1,1,1] 0=[1,1,1,1] by decide]
          rw [sound32 hn H, sound188 hn H, eval_scale]
        · change P (left [0,0,1,1,1] 1) * P (right [0,0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node181 n))
          rw [show left [0,0,1,1,1] 1=[0,1] by decide,show right [0,0,1,1,1] 1=[2,1,1] by decide]
          rw [sound35 hn H, sound181 hn H, eval_scale]
        · change P (left [0,0,1,1,1] 2) * P (right [0,0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node200 n))
          rw [show left [0,0,1,1,1] 2=[0,0,2] by decide,show right [0,0,1,1,1] 2=[2,1] by decide]
          rw [sound200 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [0,0,1,1,1] 3) * P (right [0,0,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node204 n))
          rw [show left [0,0,1,1,1] 3=[0,0,1,2] by decide,show right [0,0,1,1,1] 3=[2] by decide]
          rw [sound204 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node206 (x : ℝ) : Row := (node189 x)
private theorem sound206 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,1,1] = (eval (P threeBase) (P fiveBase) (node206 n)) := by
  exact (H.reverse [2,1,1,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound189 hn H)

noncomputable def node207 (x : ℝ) : Row := rowRule x [0,1,1,1,1] 0 (node205 x) ![(scale (node32 x) (node206 x)), (scale (node153 x) (node181 x)), (scale (node174 x) (node182 x)), (scale (node44 x) (node183 x))]
private theorem sound207 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,1,1] = (eval (P threeBase) (P fiveBase) (node207 n)) := by
  calc
    P [1,1,1,1,1] = _ := (congrArg P (by decide : [1,1,1,1,1] = bump [0,1,1,1,1] 0)).trans (H.raise [0,1,1,1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node207, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,1,1,1] 0)
      · exact (sound205 hn H)
      · funext j
        fin_cases j
        · change P (left [0,1,1,1,1] 0) * P (right [0,1,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node206 n))
          rw [show left [0,1,1,1,1] 0=[1] by decide,show right [0,1,1,1,1] 0=[2,1,1,1] by decide]
          rw [sound32 hn H, sound206 hn H, eval_scale]
        · change P (left [0,1,1,1,1] 1) * P (right [0,1,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node153 n) (node181 n))
          rw [show left [0,1,1,1,1] 1=[0,2] by decide,show right [0,1,1,1,1] 1=[2,1,1] by decide]
          rw [sound153 hn H, sound181 hn H, eval_scale]
        · change P (left [0,1,1,1,1] 2) * P (right [0,1,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node182 n))
          rw [show left [0,1,1,1,1] 2=[0,1,2] by decide,show right [0,1,1,1,1] 2=[2,1] by decide]
          rw [sound182 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [0,1,1,1,1] 3) * P (right [0,1,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node183 n))
          rw [show left [0,1,1,1,1] 3=[0,1,1,2] by decide,show right [0,1,1,1,1] 3=[2] by decide]
          rw [sound183 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node208 (x : ℝ) : Row := rowRule x [1,1,1,1,1] 4 (node207 x) ![(scale (node44 x) (node206 x)), (scale (node172 x) (node181 x)), (scale (node174 x) (node176 x)), (scale (node44 x) (node189 x))]
private theorem sound208 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,1,2] = (eval (P threeBase) (P fiveBase) (node208 n)) := by
  calc
    P [1,1,1,1,2] = _ := (congrArg P (by decide : [1,1,1,1,2] = bump [1,1,1,1,1] 4)).trans (H.raise [1,1,1,1,1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node208, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1,1] 4)
      · exact (sound207 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,1,1] 0) * P (right [1,1,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node206 n))
          rw [show left [1,1,1,1,1] 0=[2] by decide,show right [1,1,1,1,1] 0=[2,1,1,1] by decide]
          rw [sound44 hn H, sound206 hn H, eval_scale]
        · change P (left [1,1,1,1,1] 1) * P (right [1,1,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node181 n))
          rw [show left [1,1,1,1,1] 1=[1,2] by decide,show right [1,1,1,1,1] 1=[2,1,1] by decide]
          rw [sound172 hn H, sound181 hn H, eval_scale]
        · change P (left [1,1,1,1,1] 2) * P (right [1,1,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node176 n))
          rw [show left [1,1,1,1,1] 2=[1,1,2] by decide,show right [1,1,1,1,1] 2=[2,1] by decide]
          rw [sound176 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [1,1,1,1,1] 3) * P (right [1,1,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node189 n))
          rw [show left [1,1,1,1,1] 3=[1,1,1,2] by decide,show right [1,1,1,1,1] 3=[2] by decide]
          rw [sound189 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node209 (x : ℝ) : Row := rowRule x [1,1,1,1,1] 3 (node207 x) ![(scale (node44 x) (node206 x)), (scale (node172 x) (node181 x)), (scale (node174 x) (node176 x)), (scale (node44 x) (node189 x))]
private theorem sound209 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,2,1] = (eval (P threeBase) (P fiveBase) (node209 n)) := by
  calc
    P [1,1,1,2,1] = _ := (congrArg P (by decide : [1,1,1,2,1] = bump [1,1,1,1,1] 3)).trans (H.raise [1,1,1,1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node209, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1,1] 3)
      · exact (sound207 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,1,1] 0) * P (right [1,1,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node206 n))
          rw [show left [1,1,1,1,1] 0=[2] by decide,show right [1,1,1,1,1] 0=[2,1,1,1] by decide]
          rw [sound44 hn H, sound206 hn H, eval_scale]
        · change P (left [1,1,1,1,1] 1) * P (right [1,1,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node181 n))
          rw [show left [1,1,1,1,1] 1=[1,2] by decide,show right [1,1,1,1,1] 1=[2,1,1] by decide]
          rw [sound172 hn H, sound181 hn H, eval_scale]
        · change P (left [1,1,1,1,1] 2) * P (right [1,1,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node176 n))
          rw [show left [1,1,1,1,1] 2=[1,1,2] by decide,show right [1,1,1,1,1] 2=[2,1] by decide]
          rw [sound176 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [1,1,1,1,1] 3) * P (right [1,1,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node189 n))
          rw [show left [1,1,1,1,1] 3=[1,1,1,2] by decide,show right [1,1,1,1,1] 3=[2] by decide]
          rw [sound189 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node210 (x : ℝ) : Row := rowRule x [0,0,1,1,1] 0 (node203 x) ![(scale (node32 x) (node188 x)), (scale (node35 x) (node181 x)), (scale (node174 x) (node200 x)), (scale (node44 x) (node204 x))]
private theorem sound210 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1,1,1] = (eval (P threeBase) (P fiveBase) (node210 n)) := by
  calc
    P [1,0,1,1,1] = _ := (congrArg P (by decide : [1,0,1,1,1] = bump [0,0,1,1,1] 0)).trans (H.raise [0,0,1,1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node210, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1,1,1] 0)
      · exact (sound203 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,1,1,1] 0) * P (right [0,0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node188 n))
          rw [show left [0,0,1,1,1] 0=[1] by decide,show right [0,0,1,1,1] 0=[1,1,1,1] by decide]
          rw [sound32 hn H, sound188 hn H, eval_scale]
        · change P (left [0,0,1,1,1] 1) * P (right [0,0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node181 n))
          rw [show left [0,0,1,1,1] 1=[0,1] by decide,show right [0,0,1,1,1] 1=[2,1,1] by decide]
          rw [sound35 hn H, sound181 hn H, eval_scale]
        · change P (left [0,0,1,1,1] 2) * P (right [0,0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node200 n))
          rw [show left [0,0,1,1,1] 2=[0,0,2] by decide,show right [0,0,1,1,1] 2=[2,1] by decide]
          rw [sound200 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [0,0,1,1,1] 3) * P (right [0,0,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node204 n))
          rw [show left [0,0,1,1,1] 3=[0,0,1,2] by decide,show right [0,0,1,1,1] 3=[2] by decide]
          rw [sound204 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node211 (x : ℝ) : Row := (node210 x)
private theorem sound211 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,0,1] = (eval (P threeBase) (P fiveBase) (node211 n)) := by
  exact (H.reverse [1,1,1,0,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound210 hn H)

noncomputable def node212 (x : ℝ) : Row := rowRule x [1,1,1,0,1] 4 (node211 x) ![(scale (node44 x) (node197 x)), (scale (node172 x) (node186 x)), (scale (node123 x) (node176 x)), (scale (node44 x) (node188 x))]
private theorem sound212 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,0,2] = (eval (P threeBase) (P fiveBase) (node212 n)) := by
  calc
    P [1,1,1,0,2] = _ := (congrArg P (by decide : [1,1,1,0,2] = bump [1,1,1,0,1] 4)).trans (H.raise [1,1,1,0,1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node212, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,0,1] 4)
      · exact (sound211 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,0,1] 0) * P (right [1,1,1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node197 n))
          rw [show left [1,1,1,0,1] 0=[2] by decide,show right [1,1,1,0,1] 0=[2,1,0,1] by decide]
          rw [sound44 hn H, sound197 hn H, eval_scale]
        · change P (left [1,1,1,0,1] 1) * P (right [1,1,1,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node186 n))
          rw [show left [1,1,1,0,1] 1=[1,2] by decide,show right [1,1,1,0,1] 1=[2,0,1] by decide]
          rw [sound172 hn H, sound186 hn H, eval_scale]
        · change P (left [1,1,1,0,1] 2) * P (right [1,1,1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node176 n))
          rw [show left [1,1,1,0,1] 2=[1,1,2] by decide,show right [1,1,1,0,1] 2=[1,1] by decide]
          rw [sound176 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [1,1,1,0,1] 3) * P (right [1,1,1,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node188 n))
          rw [show left [1,1,1,0,1] 3=[1,1,1,1] by decide,show right [1,1,1,0,1] 3=[2] by decide]
          rw [sound188 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node213 (x : ℝ) : Row := (node195 x)
private theorem sound213 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,0,2] = (eval (P threeBase) (P fiveBase) (node213 n)) := by
  exact (H.reverse [2,1,0,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound195 hn H)

noncomputable def node214 (x : ℝ) : Row := rowRule x [1,1,1,0,2] 2 (node212 x) ![(scale (node44 x) (node213 x)), (scale (node172 x) (node180 x)), (scale (node172 x) (node176 x)), (scale (node179 x) (node188 x))]
private theorem sound214 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,0,2] = (eval (P threeBase) (P fiveBase) (node214 n)) := by
  calc
    P [1,1,2,0,2] = _ := (congrArg P (by decide : [1,1,2,0,2] = bump [1,1,1,0,2] 2)).trans (H.raise [1,1,1,0,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node214, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,0,2] 2)
      · exact (sound212 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,0,2] 0) * P (right [1,1,1,0,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node213 n))
          rw [show left [1,1,1,0,2] 0=[2] by decide,show right [1,1,1,0,2] 0=[2,1,0,2] by decide]
          rw [sound44 hn H, sound213 hn H, eval_scale]
        · change P (left [1,1,1,0,2] 1) * P (right [1,1,1,0,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node180 n))
          rw [show left [1,1,1,0,2] 1=[1,2] by decide,show right [1,1,1,0,2] 1=[2,0,2] by decide]
          rw [sound172 hn H, sound180 hn H, eval_scale]
        · change P (left [1,1,1,0,2] 2) * P (right [1,1,1,0,2] 2) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node176 n))
          rw [show left [1,1,1,0,2] 2=[1,1,2] by decide,show right [1,1,1,0,2] 2=[1,2] by decide]
          rw [sound176 hn H, sound172 hn H, eval_scale]; ring
        · change P (left [1,1,1,0,2] 3) * P (right [1,1,1,0,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node188 n))
          rw [show left [1,1,1,0,2] 3=[1,1,1,1] by decide,show right [1,1,1,0,2] 3=[3] by decide]
          rw [sound188 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node215 (x : ℝ) : Row := rowRule x [1,1,1,1,1] 2 (node207 x) ![(scale (node44 x) (node206 x)), (scale (node172 x) (node181 x)), (scale (node174 x) (node176 x)), (scale (node44 x) (node189 x))]
private theorem sound215 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,1,1] = (eval (P threeBase) (P fiveBase) (node215 n)) := by
  calc
    P [1,1,2,1,1] = _ := (congrArg P (by decide : [1,1,2,1,1] = bump [1,1,1,1,1] 2)).trans (H.raise [1,1,1,1,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node215, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1,1] 2)
      · exact (sound207 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,1,1] 0) * P (right [1,1,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node206 n))
          rw [show left [1,1,1,1,1] 0=[2] by decide,show right [1,1,1,1,1] 0=[2,1,1,1] by decide]
          rw [sound44 hn H, sound206 hn H, eval_scale]
        · change P (left [1,1,1,1,1] 1) * P (right [1,1,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node181 n))
          rw [show left [1,1,1,1,1] 1=[1,2] by decide,show right [1,1,1,1,1] 1=[2,1,1] by decide]
          rw [sound172 hn H, sound181 hn H, eval_scale]
        · change P (left [1,1,1,1,1] 2) * P (right [1,1,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node176 n))
          rw [show left [1,1,1,1,1] 2=[1,1,2] by decide,show right [1,1,1,1,1] 2=[2,1] by decide]
          rw [sound176 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [1,1,1,1,1] 3) * P (right [1,1,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node189 n))
          rw [show left [1,1,1,1,1] 3=[1,1,1,2] by decide,show right [1,1,1,1,1] 3=[2] by decide]
          rw [sound189 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node216 (x : ℝ) : Row := rowRule x [0,0,0,1,1] 1 (node199 x) ![(scale (node32 x) (node201 x)), (scale (node35 x) (node175 x)), (scale (node174 x) (node40 x)), (scale (node44 x) (node202 x))]
private theorem sound216 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,0,1,1] = (eval (P threeBase) (P fiveBase) (node216 n)) := by
  calc
    P [0,1,0,1,1] = _ := (congrArg P (by decide : [0,1,0,1,1] = bump [0,0,0,1,1] 1)).trans (H.raise [0,0,0,1,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node216, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,1,1] 1)
      · exact (sound199 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,1,1] 0) * P (right [0,0,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node201 n))
          rw [show left [0,0,0,1,1] 0=[1] by decide,show right [0,0,0,1,1] 0=[1,0,1,1] by decide]
          rw [sound32 hn H, sound201 hn H, eval_scale]
        · change P (left [0,0,0,1,1] 1) * P (right [0,0,0,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node175 n))
          rw [show left [0,0,0,1,1] 1=[0,1] by decide,show right [0,0,0,1,1] 1=[1,1,1] by decide]
          rw [sound35 hn H, sound175 hn H, eval_scale]
        · change P (left [0,0,0,1,1] 2) * P (right [0,0,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node40 n))
          rw [show left [0,0,0,1,1] 2=[0,0,1] by decide,show right [0,0,0,1,1] 2=[2,1] by decide]
          rw [sound40 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [0,0,0,1,1] 3) * P (right [0,0,0,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node202 n))
          rw [show left [0,0,0,1,1] 3=[0,0,0,2] by decide,show right [0,0,0,1,1] 3=[2] by decide]
          rw [sound202 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node217 (x : ℝ) : Row := (node187 x)
private theorem sound217 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,1,1] = (eval (P threeBase) (P fiveBase) (node217 n)) := by
  exact (H.reverse [2,0,1,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound187 hn H)

noncomputable def node218 (x : ℝ) : Row := rowRule x [0,1,0,1] 3 (embed 0) ![(scale (node32 x) (node186 x)), (embed ((node153 x) * (node123 x))), (scale (node44 x) (node173 x))]
private theorem sound218 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,1,0,2] = (eval (P threeBase) (P fiveBase) (node218 n)) := by
  calc
    P [0,1,0,2] = _ := (congrArg P (by decide : [0,1,0,2] = bump [0,1,0,1] 3)).trans (H.raise [0,1,0,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node218, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,0,1] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,1,0,1] 0) * P (right [0,1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node186 n))
          rw [show left [0,1,0,1] 0=[1] by decide,show right [0,1,0,1] 0=[2,0,1] by decide]
          rw [sound32 hn H, sound186 hn H, eval_scale]
        · change P (left [0,1,0,1] 1) * P (right [0,1,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node153 n) * (node123 n)))
          rw [show left [0,1,0,1] 1=[0,2] by decide,show right [0,1,0,1] 1=[1,1] by decide]
          rw [sound153 hn H, sound123 hn H, eval_embed]
        · change P (left [0,1,0,1] 2) * P (right [0,1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node173 n))
          rw [show left [0,1,0,1] 2=[0,1,1] by decide,show right [0,1,0,1] 2=[2] by decide]
          rw [sound173 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node219 (x : ℝ) : Row := rowRule x [0,1,0,1,1] 0 (node216 x) ![(scale (node32 x) (node217 x)), (scale (node153 x) (node175 x)), (scale (node174 x) (node173 x)), (scale (node44 x) (node218 x))]
private theorem sound219 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,0,1,1] = (eval (P threeBase) (P fiveBase) (node219 n)) := by
  calc
    P [1,1,0,1,1] = _ := (congrArg P (by decide : [1,1,0,1,1] = bump [0,1,0,1,1] 0)).trans (H.raise [0,1,0,1,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node219, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,1,0,1,1] 0)
      · exact (sound216 hn H)
      · funext j
        fin_cases j
        · change P (left [0,1,0,1,1] 0) * P (right [0,1,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node217 n))
          rw [show left [0,1,0,1,1] 0=[1] by decide,show right [0,1,0,1,1] 0=[2,0,1,1] by decide]
          rw [sound32 hn H, sound217 hn H, eval_scale]
        · change P (left [0,1,0,1,1] 1) * P (right [0,1,0,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node153 n) (node175 n))
          rw [show left [0,1,0,1,1] 1=[0,2] by decide,show right [0,1,0,1,1] 1=[1,1,1] by decide]
          rw [sound153 hn H, sound175 hn H, eval_scale]
        · change P (left [0,1,0,1,1] 2) * P (right [0,1,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node173 n))
          rw [show left [0,1,0,1,1] 2=[0,1,1] by decide,show right [0,1,0,1,1] 2=[2,1] by decide]
          rw [sound173 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [0,1,0,1,1] 3) * P (right [0,1,0,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node218 n))
          rw [show left [0,1,0,1,1] 3=[0,1,0,2] by decide,show right [0,1,0,1,1] 3=[2] by decide]
          rw [sound218 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node220 (x : ℝ) : Row := rowRule x [1,1,0,1,1] 4 (node219 x) ![(scale (node44 x) (node217 x)), (scale (node172 x) (node175 x)), (scale (node174 x) (node175 x)), (scale (node44 x) (node187 x))]
private theorem sound220 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,0,1,2] = (eval (P threeBase) (P fiveBase) (node220 n)) := by
  calc
    P [1,1,0,1,2] = _ := (congrArg P (by decide : [1,1,0,1,2] = bump [1,1,0,1,1] 4)).trans (H.raise [1,1,0,1,1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node220, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,1,1] 4)
      · exact (sound219 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,0,1,1] 0) * P (right [1,1,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node217 n))
          rw [show left [1,1,0,1,1] 0=[2] by decide,show right [1,1,0,1,1] 0=[2,0,1,1] by decide]
          rw [sound44 hn H, sound217 hn H, eval_scale]
        · change P (left [1,1,0,1,1] 1) * P (right [1,1,0,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node175 n))
          rw [show left [1,1,0,1,1] 1=[1,2] by decide,show right [1,1,0,1,1] 1=[1,1,1] by decide]
          rw [sound172 hn H, sound175 hn H, eval_scale]
        · change P (left [1,1,0,1,1] 2) * P (right [1,1,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node175 n))
          rw [show left [1,1,0,1,1] 2=[1,1,1] by decide,show right [1,1,0,1,1] 2=[2,1] by decide]
          rw [sound175 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [1,1,0,1,1] 3) * P (right [1,1,0,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node187 n))
          rw [show left [1,1,0,1,1] 3=[1,1,0,2] by decide,show right [1,1,0,1,1] 3=[2] by decide]
          rw [sound187 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node221 (x : ℝ) : Row := rowRule x [1,1,0,1,2] 1 (node220 x) ![(scale (node44 x) (node195 x)), (scale (node172 x) (node176 x)), (scale (node194 x) (node175 x)), (scale (node179 x) (node187 x))]
private theorem sound221 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,0,1,2] = (eval (P threeBase) (P fiveBase) (node221 n)) := by
  calc
    P [1,2,0,1,2] = _ := (congrArg P (by decide : [1,2,0,1,2] = bump [1,1,0,1,2] 1)).trans (H.raise [1,1,0,1,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node221, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,1,2] 1)
      · exact (sound220 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,0,1,2] 0) * P (right [1,1,0,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node195 n))
          rw [show left [1,1,0,1,2] 0=[2] by decide,show right [1,1,0,1,2] 0=[2,0,1,2] by decide]
          rw [sound44 hn H, sound195 hn H, eval_scale]
        · change P (left [1,1,0,1,2] 1) * P (right [1,1,0,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node176 n))
          rw [show left [1,1,0,1,2] 1=[1,2] by decide,show right [1,1,0,1,2] 1=[1,1,2] by decide]
          rw [sound172 hn H, sound176 hn H, eval_scale]
        · change P (left [1,1,0,1,2] 2) * P (right [1,1,0,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node175 n))
          rw [show left [1,1,0,1,2] 2=[1,1,1] by decide,show right [1,1,0,1,2] 2=[2,2] by decide]
          rw [sound175 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [1,1,0,1,2] 3) * P (right [1,1,0,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node187 n))
          rw [show left [1,1,0,1,2] 3=[1,1,0,2] by decide,show right [1,1,0,1,2] 3=[3] by decide]
          rw [sound187 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node222 (x : ℝ) : Row := rowRule x [1,1,0,1,1] 3 (node219 x) ![(scale (node44 x) (node217 x)), (scale (node172 x) (node175 x)), (scale (node174 x) (node175 x)), (scale (node44 x) (node187 x))]
private theorem sound222 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,0,2,1] = (eval (P threeBase) (P fiveBase) (node222 n)) := by
  calc
    P [1,1,0,2,1] = _ := (congrArg P (by decide : [1,1,0,2,1] = bump [1,1,0,1,1] 3)).trans (H.raise [1,1,0,1,1] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node222, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,1,1] 3)
      · exact (sound219 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,0,1,1] 0) * P (right [1,1,0,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node217 n))
          rw [show left [1,1,0,1,1] 0=[2] by decide,show right [1,1,0,1,1] 0=[2,0,1,1] by decide]
          rw [sound44 hn H, sound217 hn H, eval_scale]
        · change P (left [1,1,0,1,1] 1) * P (right [1,1,0,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node175 n))
          rw [show left [1,1,0,1,1] 1=[1,2] by decide,show right [1,1,0,1,1] 1=[1,1,1] by decide]
          rw [sound172 hn H, sound175 hn H, eval_scale]
        · change P (left [1,1,0,1,1] 2) * P (right [1,1,0,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node175 n))
          rw [show left [1,1,0,1,1] 2=[1,1,1] by decide,show right [1,1,0,1,1] 2=[2,1] by decide]
          rw [sound175 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [1,1,0,1,1] 3) * P (right [1,1,0,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node187 n))
          rw [show left [1,1,0,1,1] 3=[1,1,0,2] by decide,show right [1,1,0,1,1] 3=[2] by decide]
          rw [sound187 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node223 (x : ℝ) : Row := (node193 x)
private theorem sound223 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,2,1] = (eval (P threeBase) (P fiveBase) (node223 n)) := by
  exact (H.reverse [2,0,2,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound193 hn H)

noncomputable def node224 (x : ℝ) : ℝ := rule x [1,2] 1 0 ![(node44 x) * (node179 x)]
private theorem sound224 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,3] = (node224 n) := by
  calc
    P [1,3] = _ := (congrArg P (by decide : [1,3] = bump [1,2] 1)).trans (H.raise [1,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node224]
      apply congrArg₂ (rule (n:ℝ) [1,2] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [1,2] 0) * P (right [1,2] 0) = (node44 n) * (node179 n)
          rw [show left [1,2] 0=[2] by decide,show right [1,2] 0=[3] by decide]
          rw [sound44 hn H, sound179 hn H]

noncomputable def node225 (x : ℝ) : ℝ := (node224 x)
private theorem sound225 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1] = (node225 n) := by
  exact (H.reverse [3,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound224 hn H)

noncomputable def node226 (x : ℝ) : Row := rowRule x [1,1,0,2] 3 (embed 0) ![(scale (node44 x) (node180 x)), (embed ((node172 x) * (node172 x))), (scale (node179 x) (node175 x))]
private theorem sound226 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,0,3] = (eval (P threeBase) (P fiveBase) (node226 n)) := by
  calc
    P [1,1,0,3] = _ := (congrArg P (by decide : [1,1,0,3] = bump [1,1,0,2] 3)).trans (H.raise [1,1,0,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node226, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,0,2] 0) * P (right [1,1,0,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node180 n))
          rw [show left [1,1,0,2] 0=[2] by decide,show right [1,1,0,2] 0=[2,0,2] by decide]
          rw [sound44 hn H, sound180 hn H, eval_scale]
        · change P (left [1,1,0,2] 1) * P (right [1,1,0,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node172 n)))
          rw [show left [1,1,0,2] 1=[1,2] by decide,show right [1,1,0,2] 1=[1,2] by decide]
          rw [sound172 hn H, eval_embed]
        · change P (left [1,1,0,2] 2) * P (right [1,1,0,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node175 n))
          rw [show left [1,1,0,2] 2=[1,1,1] by decide,show right [1,1,0,2] 2=[3] by decide]
          rw [sound175 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node227 (x : ℝ) : Row := rowRule x [1,1,0,2,1] 1 (node222 x) ![(scale (node44 x) (node223 x)), (scale (node172 x) (node177 x)), (scale (node225 x) (node175 x)), (scale (node44 x) (node226 x))]
private theorem sound227 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,0,2,1] = (eval (P threeBase) (P fiveBase) (node227 n)) := by
  calc
    P [1,2,0,2,1] = _ := (congrArg P (by decide : [1,2,0,2,1] = bump [1,1,0,2,1] 1)).trans (H.raise [1,1,0,2,1] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node227, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,2,1] 1)
      · exact (sound222 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,0,2,1] 0) * P (right [1,1,0,2,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node223 n))
          rw [show left [1,1,0,2,1] 0=[2] by decide,show right [1,1,0,2,1] 0=[2,0,2,1] by decide]
          rw [sound44 hn H, sound223 hn H, eval_scale]
        · change P (left [1,1,0,2,1] 1) * P (right [1,1,0,2,1] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node177 n))
          rw [show left [1,1,0,2,1] 1=[1,2] by decide,show right [1,1,0,2,1] 1=[1,2,1] by decide]
          rw [sound172 hn H, sound177 hn H, eval_scale]
        · change P (left [1,1,0,2,1] 2) * P (right [1,1,0,2,1] 2) = eval (P threeBase) (P fiveBase) (scale (node225 n) (node175 n))
          rw [show left [1,1,0,2,1] 2=[1,1,1] by decide,show right [1,1,0,2,1] 2=[3,1] by decide]
          rw [sound175 hn H, sound225 hn H, eval_scale]; ring
        · change P (left [1,1,0,2,1] 3) * P (right [1,1,0,2,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node226 n))
          rw [show left [1,1,0,2,1] 3=[1,1,0,3] by decide,show right [1,1,0,2,1] 3=[2] by decide]
          rw [sound226 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node228 (x : ℝ) : Row := rowRule x [1,1,1,0,2] 1 (node212 x) ![(scale (node44 x) (node213 x)), (scale (node172 x) (node180 x)), (scale (node172 x) (node176 x)), (scale (node179 x) (node188 x))]
private theorem sound228 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,1,0,2] = (eval (P threeBase) (P fiveBase) (node228 n)) := by
  calc
    P [1,2,1,0,2] = _ := (congrArg P (by decide : [1,2,1,0,2] = bump [1,1,1,0,2] 1)).trans (H.raise [1,1,1,0,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node228, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,0,2] 1)
      · exact (sound212 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,0,2] 0) * P (right [1,1,1,0,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node213 n))
          rw [show left [1,1,1,0,2] 0=[2] by decide,show right [1,1,1,0,2] 0=[2,1,0,2] by decide]
          rw [sound44 hn H, sound213 hn H, eval_scale]
        · change P (left [1,1,1,0,2] 1) * P (right [1,1,1,0,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node180 n))
          rw [show left [1,1,1,0,2] 1=[1,2] by decide,show right [1,1,1,0,2] 1=[2,0,2] by decide]
          rw [sound172 hn H, sound180 hn H, eval_scale]
        · change P (left [1,1,1,0,2] 2) * P (right [1,1,1,0,2] 2) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node176 n))
          rw [show left [1,1,1,0,2] 2=[1,1,2] by decide,show right [1,1,1,0,2] 2=[1,2] by decide]
          rw [sound176 hn H, sound172 hn H, eval_scale]; ring
        · change P (left [1,1,1,0,2] 3) * P (right [1,1,1,0,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node188 n))
          rw [show left [1,1,1,0,2] 3=[1,1,1,1] by decide,show right [1,1,1,0,2] 3=[3] by decide]
          rw [sound188 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node229 (x : ℝ) : Row := rowRule x [1,0,1,1,1] 4 (node210 x) ![(scale (node44 x) (node188 x)), (scale (node123 x) (node181 x)), (scale (node174 x) (node178 x)), (scale (node44 x) (node196 x))]
private theorem sound229 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1,1,2] = (eval (P threeBase) (P fiveBase) (node229 n)) := by
  calc
    P [1,0,1,1,2] = _ := (congrArg P (by decide : [1,0,1,1,2] = bump [1,0,1,1,1] 4)).trans (H.raise [1,0,1,1,1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node229, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,1,1] 4)
      · exact (sound210 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,1,1,1] 0) * P (right [1,0,1,1,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node188 n))
          rw [show left [1,0,1,1,1] 0=[2] by decide,show right [1,0,1,1,1] 0=[1,1,1,1] by decide]
          rw [sound44 hn H, sound188 hn H, eval_scale]
        · change P (left [1,0,1,1,1] 1) * P (right [1,0,1,1,1] 1) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node181 n))
          rw [show left [1,0,1,1,1] 1=[1,1] by decide,show right [1,0,1,1,1] 1=[2,1,1] by decide]
          rw [sound123 hn H, sound181 hn H, eval_scale]
        · change P (left [1,0,1,1,1] 2) * P (right [1,0,1,1,1] 2) = eval (P threeBase) (P fiveBase) (scale (node174 n) (node178 n))
          rw [show left [1,0,1,1,1] 2=[1,0,2] by decide,show right [1,0,1,1,1] 2=[2,1] by decide]
          rw [sound178 hn H, sound174 hn H, eval_scale]; ring
        · change P (left [1,0,1,1,1] 3) * P (right [1,0,1,1,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node196 n))
          rw [show left [1,0,1,1,1] 3=[1,0,1,2] by decide,show right [1,0,1,1,1] 3=[2] by decide]
          rw [sound196 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node230 (x : ℝ) : Row := rowRule x [1,1,2] 0 (node176 x) ![(embed ((node44 x) * (node194 x))), (embed ((node172 x) * (node179 x)))]
private theorem sound230 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2] = (eval (P threeBase) (P fiveBase) (node230 n)) := by
  calc
    P [2,1,2] = _ := (congrArg P (by decide : [2,1,2] = bump [1,1,2] 0)).trans (H.raise [1,1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node230, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2] 0)
      · exact (sound176 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,2] 0) * P (right [1,1,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node194 n)))
          rw [show left [1,1,2] 0=[2] by decide,show right [1,1,2] 0=[2,2] by decide]
          rw [sound44 hn H, sound194 hn H, eval_embed]
        · change P (left [1,1,2] 1) * P (right [1,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node179 n)))
          rw [show left [1,1,2] 1=[1,2] by decide,show right [1,1,2] 1=[3] by decide]
          rw [sound172 hn H, sound179 hn H, eval_embed]

noncomputable def node231 (x : ℝ) : Row := rowRule x [1,0,1,1,2] 0 (node229 x) ![(scale (node44 x) (node189 x)), (scale (node123 x) (node230 x)), (scale (node194 x) (node178 x)), (scale (node179 x) (node196 x))]
private theorem sound231 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,1,1,2] = (eval (P threeBase) (P fiveBase) (node231 n)) := by
  calc
    P [2,0,1,1,2] = _ := (congrArg P (by decide : [2,0,1,1,2] = bump [1,0,1,1,2] 0)).trans (H.raise [1,0,1,1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node231, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,1,2] 0)
      · exact (sound229 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,1,1,2] 0) * P (right [1,0,1,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node189 n))
          rw [show left [1,0,1,1,2] 0=[2] by decide,show right [1,0,1,1,2] 0=[1,1,1,2] by decide]
          rw [sound44 hn H, sound189 hn H, eval_scale]
        · change P (left [1,0,1,1,2] 1) * P (right [1,0,1,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node230 n))
          rw [show left [1,0,1,1,2] 1=[1,1] by decide,show right [1,0,1,1,2] 1=[2,1,2] by decide]
          rw [sound123 hn H, sound230 hn H, eval_scale]
        · change P (left [1,0,1,1,2] 2) * P (right [1,0,1,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node178 n))
          rw [show left [1,0,1,1,2] 2=[1,0,2] by decide,show right [1,0,1,1,2] 2=[2,2] by decide]
          rw [sound178 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [1,0,1,1,2] 3) * P (right [1,0,1,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node196 n))
          rw [show left [1,0,1,1,2] 3=[1,0,1,2] by decide,show right [1,0,1,1,2] 3=[3] by decide]
          rw [sound196 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node232 (x : ℝ) : Row := rowRule x [0,0,0,0,1] 2 (node137 x) ![(scale (node32 x) (node198 x)), (scale (node35 x) (node159 x)), (scale (node123 x) (node40 x)), (scale (node44 x) (node118 x))]
private theorem sound232 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,0,1] = (eval (P threeBase) (P fiveBase) (node232 n)) := by
  calc
    P [0,0,1,0,1] = _ := (congrArg P (by decide : [0,0,1,0,1] = bump [0,0,0,0,1] 2)).trans (H.raise [0,0,0,0,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node232, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,0,1] 2)
      · exact (sound137 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,0,0,1] 0) * P (right [0,0,0,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node198 n))
          rw [show left [0,0,0,0,1] 0=[1] by decide,show right [0,0,0,0,1] 0=[1,0,0,1] by decide]
          rw [sound32 hn H, sound198 hn H, eval_scale]
        · change P (left [0,0,0,0,1] 1) * P (right [0,0,0,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node159 n))
          rw [show left [0,0,0,0,1] 1=[0,1] by decide,show right [0,0,0,0,1] 1=[1,0,1] by decide]
          rw [sound35 hn H, sound159 hn H, eval_scale]
        · change P (left [0,0,0,0,1] 2) * P (right [0,0,0,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node40 n))
          rw [show left [0,0,0,0,1] 2=[0,0,1] by decide,show right [0,0,0,0,1] 2=[1,1] by decide]
          rw [sound40 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [0,0,0,0,1] 3) * P (right [0,0,0,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node118 n))
          rw [show left [0,0,0,0,1] 3=[0,0,0,1] by decide,show right [0,0,0,0,1] 3=[2] by decide]
          rw [sound118 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node233 (x : ℝ) : Row := (node201 x)
private theorem sound233 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,0,1] = (eval (P threeBase) (P fiveBase) (node233 n)) := by
  exact (H.reverse [1,1,0,1] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound201 hn H)

noncomputable def node234 (x : ℝ) : Row := rowRule x [0,0,0,1] 2 (embed 0) ![(scale (node32 x) (node159 x)), (embed ((node35 x) * (node123 x))), (scale (node44 x) (node40 x))]
private theorem sound234 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [0,0,1,1] = (eval (P threeBase) (P fiveBase) (node234 n)) := by
  calc
    P [0,0,1,1] = _ := (congrArg P (by decide : [0,0,1,1] = bump [0,0,0,1] 2)).trans (H.raise [0,0,0,1] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node234, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,0,1] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [0,0,0,1] 0) * P (right [0,0,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node159 n))
          rw [show left [0,0,0,1] 0=[1] by decide,show right [0,0,0,1] 0=[1,0,1] by decide]
          rw [sound32 hn H, sound159 hn H, eval_scale]
        · change P (left [0,0,0,1] 1) * P (right [0,0,0,1] 1) = eval (P threeBase) (P fiveBase) (embed ((node35 n) * (node123 n)))
          rw [show left [0,0,0,1] 1=[0,1] by decide,show right [0,0,0,1] 1=[1,1] by decide]
          rw [sound35 hn H, sound123 hn H, eval_embed]
        · change P (left [0,0,0,1] 2) * P (right [0,0,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node40 n))
          rw [show left [0,0,0,1] 2=[0,0,1] by decide,show right [0,0,0,1] 2=[2] by decide]
          rw [sound40 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node235 (x : ℝ) : Row := rowRule x [0,0,1,0,1] 0 (node232 x) ![(scale (node32 x) (node233 x)), (scale (node35 x) (node186 x)), (scale (node123 x) (node200 x)), (scale (node44 x) (node234 x))]
private theorem sound235 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1,0,1] = (eval (P threeBase) (P fiveBase) (node235 n)) := by
  calc
    P [1,0,1,0,1] = _ := (congrArg P (by decide : [1,0,1,0,1] = bump [0,0,1,0,1] 0)).trans (H.raise [0,0,1,0,1] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node235, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [0,0,1,0,1] 0)
      · exact (sound232 hn H)
      · funext j
        fin_cases j
        · change P (left [0,0,1,0,1] 0) * P (right [0,0,1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node32 n) (node233 n))
          rw [show left [0,0,1,0,1] 0=[1] by decide,show right [0,0,1,0,1] 0=[1,1,0,1] by decide]
          rw [sound32 hn H, sound233 hn H, eval_scale]
        · change P (left [0,0,1,0,1] 1) * P (right [0,0,1,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node35 n) (node186 n))
          rw [show left [0,0,1,0,1] 1=[0,1] by decide,show right [0,0,1,0,1] 1=[2,0,1] by decide]
          rw [sound35 hn H, sound186 hn H, eval_scale]
        · change P (left [0,0,1,0,1] 2) * P (right [0,0,1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node200 n))
          rw [show left [0,0,1,0,1] 2=[0,0,2] by decide,show right [0,0,1,0,1] 2=[1,1] by decide]
          rw [sound200 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [0,0,1,0,1] 3) * P (right [0,0,1,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node234 n))
          rw [show left [0,0,1,0,1] 3=[0,0,1,1] by decide,show right [0,0,1,0,1] 3=[2] by decide]
          rw [sound234 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node236 (x : ℝ) : Row := rowRule x [1,0,1,0,1] 4 (node235 x) ![(scale (node44 x) (node233 x)), (scale (node123 x) (node186 x)), (scale (node123 x) (node178 x)), (scale (node44 x) (node201 x))]
private theorem sound236 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,1,0,2] = (eval (P threeBase) (P fiveBase) (node236 n)) := by
  calc
    P [1,0,1,0,2] = _ := (congrArg P (by decide : [1,0,1,0,2] = bump [1,0,1,0,1] 4)).trans (H.raise [1,0,1,0,1] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node236, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,0,1] 4)
      · exact (sound235 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,1,0,1] 0) * P (right [1,0,1,0,1] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node233 n))
          rw [show left [1,0,1,0,1] 0=[2] by decide,show right [1,0,1,0,1] 0=[1,1,0,1] by decide]
          rw [sound44 hn H, sound233 hn H, eval_scale]
        · change P (left [1,0,1,0,1] 1) * P (right [1,0,1,0,1] 1) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node186 n))
          rw [show left [1,0,1,0,1] 1=[1,1] by decide,show right [1,0,1,0,1] 1=[2,0,1] by decide]
          rw [sound123 hn H, sound186 hn H, eval_scale]
        · change P (left [1,0,1,0,1] 2) * P (right [1,0,1,0,1] 2) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node178 n))
          rw [show left [1,0,1,0,1] 2=[1,0,2] by decide,show right [1,0,1,0,1] 2=[1,1] by decide]
          rw [sound178 hn H, sound123 hn H, eval_scale]; ring
        · change P (left [1,0,1,0,1] 3) * P (right [1,0,1,0,1] 3) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node201 n))
          rw [show left [1,0,1,0,1] 3=[1,0,1,1] by decide,show right [1,0,1,0,1] 3=[2] by decide]
          rw [sound201 hn H, sound44 hn H, eval_scale]; ring

noncomputable def node237 (x : ℝ) : Row := rowRule x [1,0,1,0,2] 2 (node236 x) ![(scale (node44 x) (node187 x)), (scale (node123 x) (node180 x)), (scale (node172 x) (node178 x)), (scale (node179 x) (node201 x))]
private theorem sound237 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,2,0,2] = (eval (P threeBase) (P fiveBase) (node237 n)) := by
  calc
    P [1,0,2,0,2] = _ := (congrArg P (by decide : [1,0,2,0,2] = bump [1,0,1,0,2] 2)).trans (H.raise [1,0,1,0,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node237, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,1,0,2] 2)
      · exact (sound236 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,1,0,2] 0) * P (right [1,0,1,0,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node187 n))
          rw [show left [1,0,1,0,2] 0=[2] by decide,show right [1,0,1,0,2] 0=[1,1,0,2] by decide]
          rw [sound44 hn H, sound187 hn H, eval_scale]
        · change P (left [1,0,1,0,2] 1) * P (right [1,0,1,0,2] 1) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node180 n))
          rw [show left [1,0,1,0,2] 1=[1,1] by decide,show right [1,0,1,0,2] 1=[2,0,2] by decide]
          rw [sound123 hn H, sound180 hn H, eval_scale]
        · change P (left [1,0,1,0,2] 2) * P (right [1,0,1,0,2] 2) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node178 n))
          rw [show left [1,0,1,0,2] 2=[1,0,2] by decide,show right [1,0,1,0,2] 2=[1,2] by decide]
          rw [sound178 hn H, sound172 hn H, eval_scale]; ring
        · change P (left [1,0,1,0,2] 3) * P (right [1,0,1,0,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node201 n))
          rw [show left [1,0,1,0,2] 3=[1,0,1,1] by decide,show right [1,0,1,0,2] 3=[3] by decide]
          rw [sound201 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node238 (x : ℝ) : Row := rowRule x [2,0,2] 2 (node180 x) ![(embed ((node179 x) * (node172 x))), (embed ((node174 x) * (node179 x)))]
private theorem sound238 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,3] = (eval (P threeBase) (P fiveBase) (node238 n)) := by
  calc
    P [2,0,3] = _ := (congrArg P (by decide : [2,0,3] = bump [2,0,2] 2)).trans (H.raise [2,0,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node238, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,0,2] 2)
      · exact (sound180 hn H)
      · funext j
        fin_cases j
        · change P (left [2,0,2] 0) * P (right [2,0,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node172 n)))
          rw [show left [2,0,2] 0=[3] by decide,show right [2,0,2] 0=[1,2] by decide]
          rw [sound179 hn H, sound172 hn H, eval_embed]
        · change P (left [2,0,2] 1) * P (right [2,0,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node174 n) * (node179 n)))
          rw [show left [2,0,2] 1=[2,1] by decide,show right [2,0,2] 1=[3] by decide]
          rw [sound174 hn H, sound179 hn H, eval_embed]

noncomputable def node239 (x : ℝ) : Row := (node238 x)
private theorem sound239 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,0,2] = (eval (P threeBase) (P fiveBase) (node239 n)) := by
  exact (H.reverse [3,0,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound238 hn H)

noncomputable def node240 (x : ℝ) : Row := rowRule x [1,0,2] 2 (node178 x) ![(embed ((node44 x) * (node172 x))), (embed ((node123 x) * (node179 x)))]
private theorem sound240 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,0,3] = (eval (P threeBase) (P fiveBase) (node240 n)) := by
  calc
    P [1,0,3] = _ := (congrArg P (by decide : [1,0,3] = bump [1,0,2] 2)).trans (H.raise [1,0,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node240, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,2] 2)
      · exact (sound178 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,2] 0) * P (right [1,0,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node172 n)))
          rw [show left [1,0,2] 0=[2] by decide,show right [1,0,2] 0=[1,2] by decide]
          rw [sound44 hn H, sound172 hn H, eval_embed]
        · change P (left [1,0,2] 1) * P (right [1,0,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node123 n) * (node179 n)))
          rw [show left [1,0,2] 1=[1,1] by decide,show right [1,0,2] 1=[3] by decide]
          rw [sound123 hn H, sound179 hn H, eval_embed]

noncomputable def node241 (x : ℝ) : Row := rowRule x [1,0,2,0,2] 0 (node237 x) ![(scale (node44 x) (node193 x)), (scale (node123 x) (node239 x)), (scale (node172 x) (node240 x)), (scale (node179 x) (node191 x))]
private theorem sound241 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,0,2,0,2] = (eval (P threeBase) (P fiveBase) (node241 n)) := by
  calc
    P [2,0,2,0,2] = _ := (congrArg P (by decide : [2,0,2,0,2] = bump [1,0,2,0,2] 0)).trans (H.raise [1,0,2,0,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node241, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,0,2,0,2] 0)
      · exact (sound237 hn H)
      · funext j
        fin_cases j
        · change P (left [1,0,2,0,2] 0) * P (right [1,0,2,0,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node193 n))
          rw [show left [1,0,2,0,2] 0=[2] by decide,show right [1,0,2,0,2] 0=[1,2,0,2] by decide]
          rw [sound44 hn H, sound193 hn H, eval_scale]
        · change P (left [1,0,2,0,2] 1) * P (right [1,0,2,0,2] 1) = eval (P threeBase) (P fiveBase) (scale (node123 n) (node239 n))
          rw [show left [1,0,2,0,2] 1=[1,1] by decide,show right [1,0,2,0,2] 1=[3,0,2] by decide]
          rw [sound123 hn H, sound239 hn H, eval_scale]
        · change P (left [1,0,2,0,2] 2) * P (right [1,0,2,0,2] 2) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node240 n))
          rw [show left [1,0,2,0,2] 2=[1,0,3] by decide,show right [1,0,2,0,2] 2=[1,2] by decide]
          rw [sound240 hn H, sound172 hn H, eval_scale]; ring
        · change P (left [1,0,2,0,2] 3) * P (right [1,0,2,0,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node191 n))
          rw [show left [1,0,2,0,2] 3=[1,0,2,1] by decide,show right [1,0,2,0,2] 3=[3] by decide]
          rw [sound191 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node242 (x : ℝ) : Row := rowRule x [1,1,0,1,2] 0 (node220 x) ![(scale (node44 x) (node195 x)), (scale (node172 x) (node176 x)), (scale (node194 x) (node175 x)), (scale (node179 x) (node187 x))]
private theorem sound242 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,0,1,2] = (eval (P threeBase) (P fiveBase) (node242 n)) := by
  calc
    P [2,1,0,1,2] = _ := (congrArg P (by decide : [2,1,0,1,2] = bump [1,1,0,1,2] 0)).trans (H.raise [1,1,0,1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node242, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,0,1,2] 0)
      · exact (sound220 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,0,1,2] 0) * P (right [1,1,0,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node195 n))
          rw [show left [1,1,0,1,2] 0=[2] by decide,show right [1,1,0,1,2] 0=[2,0,1,2] by decide]
          rw [sound44 hn H, sound195 hn H, eval_scale]
        · change P (left [1,1,0,1,2] 1) * P (right [1,1,0,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node176 n))
          rw [show left [1,1,0,1,2] 1=[1,2] by decide,show right [1,1,0,1,2] 1=[1,1,2] by decide]
          rw [sound172 hn H, sound176 hn H, eval_scale]
        · change P (left [1,1,0,1,2] 2) * P (right [1,1,0,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node175 n))
          rw [show left [1,1,0,1,2] 2=[1,1,1] by decide,show right [1,1,0,1,2] 2=[2,2] by decide]
          rw [sound175 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [1,1,0,1,2] 3) * P (right [1,1,0,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node187 n))
          rw [show left [1,1,0,1,2] 3=[1,1,0,2] by decide,show right [1,1,0,1,2] 3=[3] by decide]
          rw [sound187 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node243 (x : ℝ) : ℝ := rule x [2,2] 1 0 ![(node179 x) * (node179 x)]
private theorem sound243 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3] = (node243 n) := by
  calc
    P [2,3] = _ := (congrArg P (by decide : [2,3] = bump [2,2] 1)).trans (H.raise [2,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node243]
      apply congrArg₂ (rule (n:ℝ) [2,2] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [2,2] 0) * P (right [2,2] 0) = (node179 n) * (node179 n)
          rw [show left [2,2] 0=[3] by decide,show right [2,2] 0=[3] by decide]
          rw [sound179 hn H]

noncomputable def node244 (x : ℝ) : Row := rowRule x [1,1,2] 1 (node176 x) ![(embed ((node44 x) * (node194 x))), (embed ((node172 x) * (node179 x)))]
private theorem sound244 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,2] = (eval (P threeBase) (P fiveBase) (node244 n)) := by
  calc
    P [1,2,2] = _ := (congrArg P (by decide : [1,2,2] = bump [1,1,2] 1)).trans (H.raise [1,1,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node244, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2] 1)
      · exact (sound176 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,2] 0) * P (right [1,1,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node194 n)))
          rw [show left [1,1,2] 0=[2] by decide,show right [1,1,2] 0=[2,2] by decide]
          rw [sound44 hn H, sound194 hn H, eval_embed]
        · change P (left [1,1,2] 1) * P (right [1,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node179 n)))
          rw [show left [1,1,2] 1=[1,2] by decide,show right [1,1,2] 1=[3] by decide]
          rw [sound172 hn H, sound179 hn H, eval_embed]

noncomputable def node245 (x : ℝ) : ℝ := (node243 x)
private theorem sound245 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2] = (node245 n) := by
  exact (H.reverse [3,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound243 hn H)

noncomputable def node246 (x : ℝ) : Row := rowRule x [1,2,2] 0 (node244 x) ![(embed ((node44 x) * (node245 x))), (embed ((node224 x) * (node179 x)))]
private theorem sound246 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2] = (eval (P threeBase) (P fiveBase) (node246 n)) := by
  calc
    P [2,2,2] = _ := (congrArg P (by decide : [2,2,2] = bump [1,2,2] 0)).trans (H.raise [1,2,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node246, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2] 0)
      · exact (sound244 hn H)
      · funext j
        fin_cases j
        · change P (left [1,2,2] 0) * P (right [1,2,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node245 n)))
          rw [show left [1,2,2] 0=[2] by decide,show right [1,2,2] 0=[3,2] by decide]
          rw [sound44 hn H, sound245 hn H, eval_embed]
        · change P (left [1,2,2] 1) * P (right [1,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node179 n)))
          rw [show left [1,2,2] 1=[1,3] by decide,show right [1,2,2] 1=[3] by decide]
          rw [sound224 hn H, sound179 hn H, eval_embed]

noncomputable def node247 (x : ℝ) : Row := rowRule x [2,2,2] 2 (node246 x) ![(embed ((node179 x) * (node245 x))), (embed ((node243 x) * (node179 x)))]
private theorem sound247 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,3] = (eval (P threeBase) (P fiveBase) (node247 n)) := by
  calc
    P [2,2,3] = _ := (congrArg P (by decide : [2,2,3] = bump [2,2,2] 2)).trans (H.raise [2,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node247, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2] 2)
      · exact (sound246 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2] 0) * P (right [2,2,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node245 n)))
          rw [show left [2,2,2] 0=[3] by decide,show right [2,2,2] 0=[3,2] by decide]
          rw [sound179 hn H, sound245 hn H, eval_embed]
        · change P (left [2,2,2] 1) * P (right [2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node179 n)))
          rw [show left [2,2,2] 1=[2,3] by decide,show right [2,2,2] 1=[3] by decide]
          rw [sound243 hn H, sound179 hn H, eval_embed]

noncomputable def node248 (x : ℝ) : Row := rowRule x [2,2,2] 1 (node246 x) ![(embed ((node179 x) * (node245 x))), (embed ((node243 x) * (node179 x)))]
private theorem sound248 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3,2] = (eval (P threeBase) (P fiveBase) (node248 n)) := by
  calc
    P [2,3,2] = _ := (congrArg P (by decide : [2,3,2] = bump [2,2,2] 1)).trans (H.raise [2,2,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node248, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2] 1)
      · exact (sound246 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2] 0) * P (right [2,2,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node245 n)))
          rw [show left [2,2,2] 0=[3] by decide,show right [2,2,2] 0=[3,2] by decide]
          rw [sound179 hn H, sound245 hn H, eval_embed]
        · change P (left [2,2,2] 1) * P (right [2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node179 n)))
          rw [show left [2,2,2] 1=[2,3] by decide,show right [2,2,2] 1=[3] by decide]
          rw [sound243 hn H, sound179 hn H, eval_embed]

noncomputable def node249 (x : ℝ) : Row := rowRule x [2,1,2] 2 (node230 x) ![(embed ((node179 x) * (node194 x))), (embed ((node194 x) * (node179 x)))]
private theorem sound249 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,3] = (eval (P threeBase) (P fiveBase) (node249 n)) := by
  calc
    P [2,1,3] = _ := (congrArg P (by decide : [2,1,3] = bump [2,1,2] 2)).trans (H.raise [2,1,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node249, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2] 2)
      · exact (sound230 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,2] 0) * P (right [2,1,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node194 n)))
          rw [show left [2,1,2] 0=[3] by decide,show right [2,1,2] 0=[2,2] by decide]
          rw [sound179 hn H, sound194 hn H, eval_embed]
        · change P (left [2,1,2] 1) * P (right [2,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node194 n) * (node179 n)))
          rw [show left [2,1,2] 1=[2,2] by decide,show right [2,1,2] 1=[3] by decide]
          rw [sound194 hn H, sound179 hn H, eval_embed]

noncomputable def node250 (x : ℝ) : ℝ := single x (4)
private theorem sound250 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [4] = (node250 n) := by
  exact H.one (4) (by omega)

noncomputable def node251 (x : ℝ) : Row := rowRule x [2,1,3] 0 (node249 x) ![(embed ((node179 x) * (node243 x))), (embed ((node194 x) * (node250 x)))]
private theorem sound251 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,3] = (eval (P threeBase) (P fiveBase) (node251 n)) := by
  calc
    P [3,1,3] = _ := (congrArg P (by decide : [3,1,3] = bump [2,1,3] 0)).trans (H.raise [2,1,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node251, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,3] 0)
      · exact (sound249 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,3] 0) * P (right [2,1,3] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node243 n)))
          rw [show left [2,1,3] 0=[3] by decide,show right [2,1,3] 0=[2,3] by decide]
          rw [sound179 hn H, sound243 hn H, eval_embed]
        · change P (left [2,1,3] 1) * P (right [2,1,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node194 n) * (node250 n)))
          rw [show left [2,1,3] 1=[2,2] by decide,show right [2,1,3] 1=[4] by decide]
          rw [sound194 hn H, sound250 hn H, eval_embed]

noncomputable def node252 (x : ℝ) : Row := (node247 x)
private theorem sound252 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2,2] = (eval (P threeBase) (P fiveBase) (node252 n)) := by
  exact (H.reverse [3,2,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound247 hn H)

noncomputable def node253 (x : ℝ) : Row := rowRule x [1,2,2] 2 (node244 x) ![(embed ((node44 x) * (node245 x))), (embed ((node224 x) * (node179 x)))]
private theorem sound253 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,3] = (eval (P threeBase) (P fiveBase) (node253 n)) := by
  calc
    P [1,2,3] = _ := (congrArg P (by decide : [1,2,3] = bump [1,2,2] 2)).trans (H.raise [1,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node253, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2] 2)
      · exact (sound244 hn H)
      · funext j
        fin_cases j
        · change P (left [1,2,2] 0) * P (right [1,2,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node245 n)))
          rw [show left [1,2,2] 0=[2] by decide,show right [1,2,2] 0=[3,2] by decide]
          rw [sound44 hn H, sound245 hn H, eval_embed]
        · change P (left [1,2,2] 1) * P (right [1,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node179 n)))
          rw [show left [1,2,2] 1=[1,3] by decide,show right [1,2,2] 1=[3] by decide]
          rw [sound224 hn H, sound179 hn H, eval_embed]

noncomputable def node254 (x : ℝ) : Row := rowRule x [1,2,2,2] 3 (embed 0) ![(scale (node44 x) (node252 x)), (embed ((node224 x) * (node245 x))), (scale (node179 x) (node253 x))]
private theorem sound254 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,2,3] = (eval (P threeBase) (P fiveBase) (node254 n)) := by
  calc
    P [1,2,2,3] = _ := (congrArg P (by decide : [1,2,2,3] = bump [1,2,2,2] 3)).trans (H.raise [1,2,2,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node254, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,2,2,2] 0) * P (right [1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node252 n))
          rw [show left [1,2,2,2] 0=[2] by decide,show right [1,2,2,2] 0=[3,2,2] by decide]
          rw [sound44 hn H, sound252 hn H, eval_scale]
        · change P (left [1,2,2,2] 1) * P (right [1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node245 n)))
          rw [show left [1,2,2,2] 1=[1,3] by decide,show right [1,2,2,2] 1=[3,2] by decide]
          rw [sound224 hn H, sound245 hn H, eval_embed]
        · change P (left [1,2,2,2] 2) * P (right [1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node253 n))
          rw [show left [1,2,2,2] 2=[1,2,3] by decide,show right [1,2,2,2] 2=[3] by decide]
          rw [sound253 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node255 (x : ℝ) : Row := rowRule x [1,2,2,2] 2 (embed 0) ![(scale (node44 x) (node252 x)), (embed ((node224 x) * (node245 x))), (scale (node179 x) (node253 x))]
private theorem sound255 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,3,2] = (eval (P threeBase) (P fiveBase) (node255 n)) := by
  calc
    P [1,2,3,2] = _ := (congrArg P (by decide : [1,2,3,2] = bump [1,2,2,2] 2)).trans (H.raise [1,2,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node255, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2,2] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,2,2,2] 0) * P (right [1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node252 n))
          rw [show left [1,2,2,2] 0=[2] by decide,show right [1,2,2,2] 0=[3,2,2] by decide]
          rw [sound44 hn H, sound252 hn H, eval_scale]
        · change P (left [1,2,2,2] 1) * P (right [1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node245 n)))
          rw [show left [1,2,2,2] 1=[1,3] by decide,show right [1,2,2,2] 1=[3,2] by decide]
          rw [sound224 hn H, sound245 hn H, eval_embed]
        · change P (left [1,2,2,2] 2) * P (right [1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node253 n))
          rw [show left [1,2,2,2] 2=[1,2,3] by decide,show right [1,2,2,2] 2=[3] by decide]
          rw [sound253 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node256 (x : ℝ) : Row := rowRule x [1,2,2,2] 1 (embed 0) ![(scale (node44 x) (node252 x)), (embed ((node224 x) * (node245 x))), (scale (node179 x) (node253 x))]
private theorem sound256 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,3,2,2] = (eval (P threeBase) (P fiveBase) (node256 n)) := by
  calc
    P [1,3,2,2] = _ := (congrArg P (by decide : [1,3,2,2] = bump [1,2,2,2] 1)).trans (H.raise [1,2,2,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node256, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2,2] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,2,2,2] 0) * P (right [1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node252 n))
          rw [show left [1,2,2,2] 0=[2] by decide,show right [1,2,2,2] 0=[3,2,2] by decide]
          rw [sound44 hn H, sound252 hn H, eval_scale]
        · change P (left [1,2,2,2] 1) * P (right [1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node245 n)))
          rw [show left [1,2,2,2] 1=[1,3] by decide,show right [1,2,2,2] 1=[3,2] by decide]
          rw [sound224 hn H, sound245 hn H, eval_embed]
        · change P (left [1,2,2,2] 2) * P (right [1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node253 n))
          rw [show left [1,2,2,2] 2=[1,2,3] by decide,show right [1,2,2,2] 2=[3] by decide]
          rw [sound253 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node257 (x : ℝ) : Row := (node249 x)
private theorem sound257 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,2] = (eval (P threeBase) (P fiveBase) (node257 n)) := by
  exact (H.reverse [3,1,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound249 hn H)

noncomputable def node258 (x : ℝ) : Row := rowRule x [2,2,1,2] 3 (embed 0) ![(scale (node179 x) (node257 x)), (embed ((node243 x) * (node194 x))), (scale (node179 x) (node246 x))]
private theorem sound258 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,1,3] = (eval (P threeBase) (P fiveBase) (node258 n)) := by
  calc
    P [2,2,1,3] = _ := (congrArg P (by decide : [2,2,1,3] = bump [2,2,1,2] 3)).trans (H.raise [2,2,1,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node258, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,2,1,2] 0) * P (right [2,2,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node257 n))
          rw [show left [2,2,1,2] 0=[3] by decide,show right [2,2,1,2] 0=[3,1,2] by decide]
          rw [sound179 hn H, sound257 hn H, eval_scale]
        · change P (left [2,2,1,2] 1) * P (right [2,2,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node194 n)))
          rw [show left [2,2,1,2] 1=[2,3] by decide,show right [2,2,1,2] 1=[2,2] by decide]
          rw [sound243 hn H, sound194 hn H, eval_embed]
        · change P (left [2,2,1,2] 2) * P (right [2,2,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node246 n))
          rw [show left [2,2,1,2] 2=[2,2,2] by decide,show right [2,2,1,2] 2=[3] by decide]
          rw [sound246 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node259 (x : ℝ) : Row := rowRule x [1,2,2,2] 0 (embed 0) ![(scale (node44 x) (node252 x)), (embed ((node224 x) * (node245 x))), (scale (node179 x) (node253 x))]
private theorem sound259 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,2] = (eval (P threeBase) (P fiveBase) (node259 n)) := by
  calc
    P [2,2,2,2] = _ := (congrArg P (by decide : [2,2,2,2] = bump [1,2,2,2] 0)).trans (H.raise [1,2,2,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node259, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2,2] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,2,2,2] 0) * P (right [1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node252 n))
          rw [show left [1,2,2,2] 0=[2] by decide,show right [1,2,2,2] 0=[3,2,2] by decide]
          rw [sound44 hn H, sound252 hn H, eval_scale]
        · change P (left [1,2,2,2] 1) * P (right [1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node245 n)))
          rw [show left [1,2,2,2] 1=[1,3] by decide,show right [1,2,2,2] 1=[3,2] by decide]
          rw [sound224 hn H, sound245 hn H, eval_embed]
        · change P (left [1,2,2,2] 2) * P (right [1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node253 n))
          rw [show left [1,2,2,2] 2=[1,2,3] by decide,show right [1,2,2,2] 2=[3] by decide]
          rw [sound253 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node260 (x : ℝ) : Row := rowRule x [2,2,2,2] 3 (embed 0) ![(scale (node179 x) (node252 x)), (embed ((node243 x) * (node245 x))), (scale (node179 x) (node247 x))]
private theorem sound260 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,3] = (eval (P threeBase) (P fiveBase) (node260 n)) := by
  calc
    P [2,2,2,3] = _ := (congrArg P (by decide : [2,2,2,3] = bump [2,2,2,2] 3)).trans (H.raise [2,2,2,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node260, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,2,2,2] 0) * P (right [2,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node252 n))
          rw [show left [2,2,2,2] 0=[3] by decide,show right [2,2,2,2] 0=[3,2,2] by decide]
          rw [sound179 hn H, sound252 hn H, eval_scale]
        · change P (left [2,2,2,2] 1) * P (right [2,2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node245 n)))
          rw [show left [2,2,2,2] 1=[2,3] by decide,show right [2,2,2,2] 1=[3,2] by decide]
          rw [sound243 hn H, sound245 hn H, eval_embed]
        · change P (left [2,2,2,2] 2) * P (right [2,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node247 n))
          rw [show left [2,2,2,2] 2=[2,2,3] by decide,show right [2,2,2,2] 2=[3] by decide]
          rw [sound247 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node261 (x : ℝ) : Row := rowRule x [2,2,2,2] 2 (embed 0) ![(scale (node179 x) (node252 x)), (embed ((node243 x) * (node245 x))), (scale (node179 x) (node247 x))]
private theorem sound261 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,3,2] = (eval (P threeBase) (P fiveBase) (node261 n)) := by
  calc
    P [2,2,3,2] = _ := (congrArg P (by decide : [2,2,3,2] = bump [2,2,2,2] 2)).trans (H.raise [2,2,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node261, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,2] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,2,2,2] 0) * P (right [2,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node252 n))
          rw [show left [2,2,2,2] 0=[3] by decide,show right [2,2,2,2] 0=[3,2,2] by decide]
          rw [sound179 hn H, sound252 hn H, eval_scale]
        · change P (left [2,2,2,2] 1) * P (right [2,2,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node245 n)))
          rw [show left [2,2,2,2] 1=[2,3] by decide,show right [2,2,2,2] 1=[3,2] by decide]
          rw [sound243 hn H, sound245 hn H, eval_embed]
        · change P (left [2,2,2,2] 2) * P (right [2,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node247 n))
          rw [show left [2,2,2,2] 2=[2,2,3] by decide,show right [2,2,2,2] 2=[3] by decide]
          rw [sound247 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node262 (x : ℝ) : Row := rowRule x [2,1,2,2] 2 (embed 0) ![(scale (node179 x) (node246 x)), (embed ((node194 x) * (node245 x))), (scale (node179 x) (node249 x))]
private theorem sound262 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,3,2] = (eval (P threeBase) (P fiveBase) (node262 n)) := by
  calc
    P [2,1,3,2] = _ := (congrArg P (by decide : [2,1,3,2] = bump [2,1,2,2] 2)).trans (H.raise [2,1,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node262, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,2] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,1,2,2] 0) * P (right [2,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node246 n))
          rw [show left [2,1,2,2] 0=[3] by decide,show right [2,1,2,2] 0=[2,2,2] by decide]
          rw [sound179 hn H, sound246 hn H, eval_scale]
        · change P (left [2,1,2,2] 1) * P (right [2,1,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node194 n) * (node245 n)))
          rw [show left [2,1,2,2] 1=[2,2] by decide,show right [2,1,2,2] 1=[3,2] by decide]
          rw [sound194 hn H, sound245 hn H, eval_embed]
        · change P (left [2,1,2,2] 2) * P (right [2,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node249 n))
          rw [show left [2,1,2,2] 2=[2,1,3] by decide,show right [2,1,2,2] 2=[3] by decide]
          rw [sound249 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node263 (x : ℝ) : Row := (node262 x)
private theorem sound263 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3,1,2] = (eval (P threeBase) (P fiveBase) (node263 n)) := by
  exact (H.reverse [2,3,1,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound262 hn H)

noncomputable def node264 (x : ℝ) : Row := rowRule x [2,2,1,3] 1 (embed 0) ![(scale (node179 x) (node251 x)), (embed ((node243 x) * (node243 x))), (scale (node250 x) (node246 x))]
private theorem sound264 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3,1,3] = (eval (P threeBase) (P fiveBase) (node264 n)) := by
  calc
    P [2,3,1,3] = _ := (congrArg P (by decide : [2,3,1,3] = bump [2,2,1,3] 1)).trans (H.raise [2,2,1,3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node264, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,3] 1)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,2,1,3] 0) * P (right [2,2,1,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node251 n))
          rw [show left [2,2,1,3] 0=[3] by decide,show right [2,2,1,3] 0=[3,1,3] by decide]
          rw [sound179 hn H, sound251 hn H, eval_scale]
        · change P (left [2,2,1,3] 1) * P (right [2,2,1,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node243 n)))
          rw [show left [2,2,1,3] 1=[2,3] by decide,show right [2,2,1,3] 1=[2,3] by decide]
          rw [sound243 hn H, eval_embed]
        · change P (left [2,2,1,3] 2) * P (right [2,2,1,3] 2) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node246 n))
          rw [show left [2,2,1,3] 2=[2,2,2] by decide,show right [2,2,1,3] 2=[4] by decide]
          rw [sound246 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node265 (x : ℝ) : ℝ := rule x [2,3] 0 0 ![(node179 x) * (node250 x)]
private theorem sound265 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,3] = (node265 n) := by
  calc
    P [3,3] = _ := (congrArg P (by decide : [3,3] = bump [2,3] 0)).trans (H.raise [2,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node265]
      apply congrArg₂ (rule (n:ℝ) [2,3] 0)
      · rfl
      · funext j
        fin_cases j
        · change P (left [2,3] 0) * P (right [2,3] 0) = (node179 n) * (node250 n)
          rw [show left [2,3] 0=[3] by decide,show right [2,3] 0=[4] by decide]
          rw [sound179 hn H, sound250 hn H]

noncomputable def node266 (x : ℝ) : Row := rowRule x [2,1,2,3] 0 (embed 0) ![(scale (node179 x) (node247 x)), (embed ((node194 x) * (node265 x))), (scale (node250 x) (node249 x))]
private theorem sound266 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,2,3] = (eval (P threeBase) (P fiveBase) (node266 n)) := by
  calc
    P [3,1,2,3] = _ := (congrArg P (by decide : [3,1,2,3] = bump [2,1,2,3] 0)).trans (H.raise [2,1,2,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node266, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,3] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,1,2,3] 0) * P (right [2,1,2,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node247 n))
          rw [show left [2,1,2,3] 0=[3] by decide,show right [2,1,2,3] 0=[2,2,3] by decide]
          rw [sound179 hn H, sound247 hn H, eval_scale]
        · change P (left [2,1,2,3] 1) * P (right [2,1,2,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node194 n) * (node265 n)))
          rw [show left [2,1,2,3] 1=[2,2] by decide,show right [2,1,2,3] 1=[3,3] by decide]
          rw [sound194 hn H, sound265 hn H, eval_embed]
        · change P (left [2,1,2,3] 2) * P (right [2,1,2,3] 2) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node249 n))
          rw [show left [2,1,2,3] 2=[2,1,3] by decide,show right [2,1,2,3] 2=[4] by decide]
          rw [sound249 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node267 (x : ℝ) : Row := rowRule x [2,1,2,2] 3 (embed 0) ![(scale (node179 x) (node246 x)), (embed ((node194 x) * (node245 x))), (scale (node179 x) (node249 x))]
private theorem sound267 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2,3] = (eval (P threeBase) (P fiveBase) (node267 n)) := by
  calc
    P [2,1,2,3] = _ := (congrArg P (by decide : [2,1,2,3] = bump [2,1,2,2] 3)).trans (H.raise [2,1,2,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node267, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,1,2,2] 0) * P (right [2,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node246 n))
          rw [show left [2,1,2,2] 0=[3] by decide,show right [2,1,2,2] 0=[2,2,2] by decide]
          rw [sound179 hn H, sound246 hn H, eval_scale]
        · change P (left [2,1,2,2] 1) * P (right [2,1,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node194 n) * (node245 n)))
          rw [show left [2,1,2,2] 1=[2,2] by decide,show right [2,1,2,2] 1=[3,2] by decide]
          rw [sound194 hn H, sound245 hn H, eval_embed]
        · change P (left [2,1,2,2] 2) * P (right [2,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node249 n))
          rw [show left [2,1,2,2] 2=[2,1,3] by decide,show right [2,1,2,2] 2=[3] by decide]
          rw [sound249 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node268 (x : ℝ) : Row := (node267 x)
private theorem sound268 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2,1,2] = (eval (P threeBase) (P fiveBase) (node268 n)) := by
  exact (H.reverse [3,2,1,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound267 hn H)

noncomputable def node269 (x : ℝ) : Row := rowRule x [1,1,1,2] 0 (embed 0) ![(scale (node44 x) (node230 x)), (embed ((node172 x) * (node194 x))), (scale (node179 x) (node176 x))]
private theorem sound269 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,1,2] = (eval (P threeBase) (P fiveBase) (node269 n)) := by
  calc
    P [2,1,1,2] = _ := (congrArg P (by decide : [2,1,1,2] = bump [1,1,1,2] 0)).trans (H.raise [1,1,1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node269, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,2] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,1,2] 0) * P (right [1,1,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node230 n))
          rw [show left [1,1,1,2] 0=[2] by decide,show right [1,1,1,2] 0=[2,1,2] by decide]
          rw [sound44 hn H, sound230 hn H, eval_scale]
        · change P (left [1,1,1,2] 1) * P (right [1,1,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node194 n)))
          rw [show left [1,1,1,2] 1=[1,2] by decide,show right [1,1,1,2] 1=[2,2] by decide]
          rw [sound172 hn H, sound194 hn H, eval_embed]
        · change P (left [1,1,1,2] 2) * P (right [1,1,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node176 n))
          rw [show left [1,1,1,2] 2=[1,1,2] by decide,show right [1,1,1,2] 2=[3] by decide]
          rw [sound176 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node270 (x : ℝ) : Row := rowRule x [1,1,1,1,2] 3 (node208 x) ![(scale (node44 x) (node269 x)), (scale (node172 x) (node230 x)), (scale (node194 x) (node176 x)), (scale (node179 x) (node189 x))]
private theorem sound270 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,2,2] = (eval (P threeBase) (P fiveBase) (node270 n)) := by
  calc
    P [1,1,1,2,2] = _ := (congrArg P (by decide : [1,1,1,2,2] = bump [1,1,1,1,2] 3)).trans (H.raise [1,1,1,1,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node270, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1,2] 3)
      · exact (sound208 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,1,2] 0) * P (right [1,1,1,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node269 n))
          rw [show left [1,1,1,1,2] 0=[2] by decide,show right [1,1,1,1,2] 0=[2,1,1,2] by decide]
          rw [sound44 hn H, sound269 hn H, eval_scale]
        · change P (left [1,1,1,1,2] 1) * P (right [1,1,1,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node230 n))
          rw [show left [1,1,1,1,2] 1=[1,2] by decide,show right [1,1,1,1,2] 1=[2,1,2] by decide]
          rw [sound172 hn H, sound230 hn H, eval_scale]
        · change P (left [1,1,1,1,2] 2) * P (right [1,1,1,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node176 n))
          rw [show left [1,1,1,1,2] 2=[1,1,2] by decide,show right [1,1,1,1,2] 2=[2,2] by decide]
          rw [sound176 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [1,1,1,1,2] 3) * P (right [1,1,1,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node189 n))
          rw [show left [1,1,1,1,2] 3=[1,1,1,2] by decide,show right [1,1,1,1,2] 3=[3] by decide]
          rw [sound189 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node271 (x : ℝ) : Row := rowRule x [1,1,2] 2 (node176 x) ![(embed ((node44 x) * (node194 x))), (embed ((node172 x) * (node179 x)))]
private theorem sound271 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,3] = (eval (P threeBase) (P fiveBase) (node271 n)) := by
  calc
    P [1,1,3] = _ := (congrArg P (by decide : [1,1,3] = bump [1,1,2] 2)).trans (H.raise [1,1,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node271, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2] 2)
      · exact (sound176 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,2] 0) * P (right [1,1,2] 0) = eval (P threeBase) (P fiveBase) (embed ((node44 n) * (node194 n)))
          rw [show left [1,1,2] 0=[2] by decide,show right [1,1,2] 0=[2,2] by decide]
          rw [sound44 hn H, sound194 hn H, eval_embed]
        · change P (left [1,1,2] 1) * P (right [1,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node179 n)))
          rw [show left [1,1,2] 1=[1,2] by decide,show right [1,1,2] 1=[3] by decide]
          rw [sound172 hn H, sound179 hn H, eval_embed]

noncomputable def node272 (x : ℝ) : Row := rowRule x [1,1,2,2] 0 (embed 0) ![(scale (node44 x) (node246 x)), (embed ((node172 x) * (node245 x))), (scale (node179 x) (node271 x))]
private theorem sound272 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2,2] = (eval (P threeBase) (P fiveBase) (node272 n)) := by
  calc
    P [2,1,2,2] = _ := (congrArg P (by decide : [2,1,2,2] = bump [1,1,2,2] 0)).trans (H.raise [1,1,2,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node272, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2,2] 0)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,2,2] 0) * P (right [1,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node246 n))
          rw [show left [1,1,2,2] 0=[2] by decide,show right [1,1,2,2] 0=[2,2,2] by decide]
          rw [sound44 hn H, sound246 hn H, eval_scale]
        · change P (left [1,1,2,2] 1) * P (right [1,1,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node245 n)))
          rw [show left [1,1,2,2] 1=[1,2] by decide,show right [1,1,2,2] 1=[3,2] by decide]
          rw [sound172 hn H, sound245 hn H, eval_embed]
        · change P (left [1,1,2,2] 2) * P (right [1,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node271 n))
          rw [show left [1,1,2,2] 2=[1,1,3] by decide,show right [1,1,2,2] 2=[3] by decide]
          rw [sound271 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node273 (x : ℝ) : Row := rowRule x [1,1,1,2] 3 (embed 0) ![(scale (node44 x) (node230 x)), (embed ((node172 x) * (node194 x))), (scale (node179 x) (node176 x))]
private theorem sound273 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,1,3] = (eval (P threeBase) (P fiveBase) (node273 n)) := by
  calc
    P [1,1,1,3] = _ := (congrArg P (by decide : [1,1,1,3] = bump [1,1,1,2] 3)).trans (H.raise [1,1,1,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node273, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,1,2] 0) * P (right [1,1,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node230 n))
          rw [show left [1,1,1,2] 0=[2] by decide,show right [1,1,1,2] 0=[2,1,2] by decide]
          rw [sound44 hn H, sound230 hn H, eval_scale]
        · change P (left [1,1,1,2] 1) * P (right [1,1,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node194 n)))
          rw [show left [1,1,1,2] 1=[1,2] by decide,show right [1,1,1,2] 1=[2,2] by decide]
          rw [sound172 hn H, sound194 hn H, eval_embed]
        · change P (left [1,1,1,2] 2) * P (right [1,1,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node176 n))
          rw [show left [1,1,1,2] 2=[1,1,2] by decide,show right [1,1,1,2] 2=[3] by decide]
          rw [sound176 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node274 (x : ℝ) : Row := rowRule x [1,1,1,2,2] 2 (node270 x) ![(scale (node44 x) (node272 x)), (scale (node172 x) (node246 x)), (scale (node245 x) (node176 x)), (scale (node179 x) (node273 x))]
private theorem sound274 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,2,2] = (eval (P threeBase) (P fiveBase) (node274 n)) := by
  calc
    P [1,1,2,2,2] = _ := (congrArg P (by decide : [1,1,2,2,2] = bump [1,1,1,2,2] 2)).trans (H.raise [1,1,1,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node274, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,2,2] 2)
      · exact (sound270 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,2,2] 0) * P (right [1,1,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node272 n))
          rw [show left [1,1,1,2,2] 0=[2] by decide,show right [1,1,1,2,2] 0=[2,1,2,2] by decide]
          rw [sound44 hn H, sound272 hn H, eval_scale]
        · change P (left [1,1,1,2,2] 1) * P (right [1,1,1,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node246 n))
          rw [show left [1,1,1,2,2] 1=[1,2] by decide,show right [1,1,1,2,2] 1=[2,2,2] by decide]
          rw [sound172 hn H, sound246 hn H, eval_scale]
        · change P (left [1,1,1,2,2] 2) * P (right [1,1,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node176 n))
          rw [show left [1,1,1,2,2] 2=[1,1,2] by decide,show right [1,1,1,2,2] 2=[3,2] by decide]
          rw [sound176 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [1,1,1,2,2] 3) * P (right [1,1,1,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node273 n))
          rw [show left [1,1,1,2,2] 3=[1,1,1,3] by decide,show right [1,1,1,2,2] 3=[3] by decide]
          rw [sound273 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node275 (x : ℝ) : Row := rowRule x [1,1,2,2] 3 (embed 0) ![(scale (node44 x) (node246 x)), (embed ((node172 x) * (node245 x))), (scale (node179 x) (node271 x))]
private theorem sound275 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,3] = (eval (P threeBase) (P fiveBase) (node275 n)) := by
  calc
    P [1,1,2,3] = _ := (congrArg P (by decide : [1,1,2,3] = bump [1,1,2,2] 3)).trans (H.raise [1,1,2,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node275, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,2,2] 0) * P (right [1,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node246 n))
          rw [show left [1,1,2,2] 0=[2] by decide,show right [1,1,2,2] 0=[2,2,2] by decide]
          rw [sound44 hn H, sound246 hn H, eval_scale]
        · change P (left [1,1,2,2] 1) * P (right [1,1,2,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node245 n)))
          rw [show left [1,1,2,2] 1=[1,2] by decide,show right [1,1,2,2] 1=[3,2] by decide]
          rw [sound172 hn H, sound245 hn H, eval_embed]
        · change P (left [1,1,2,2] 2) * P (right [1,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node271 n))
          rw [show left [1,1,2,2] 2=[1,1,3] by decide,show right [1,1,2,2] 2=[3] by decide]
          rw [sound271 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node276 (x : ℝ) : Row := rowRule x [1,1,2,2,2] 1 (node274 x) ![(scale (node44 x) (node259 x)), (scale (node172 x) (node252 x)), (scale (node245 x) (node271 x)), (scale (node179 x) (node275 x))]
private theorem sound276 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,2,2,2] = (eval (P threeBase) (P fiveBase) (node276 n)) := by
  calc
    P [1,2,2,2,2] = _ := (congrArg P (by decide : [1,2,2,2,2] = bump [1,1,2,2,2] 1)).trans (H.raise [1,1,2,2,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node276, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2,2,2] 1)
      · exact (sound274 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,2,2,2] 0) * P (right [1,1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node259 n))
          rw [show left [1,1,2,2,2] 0=[2] by decide,show right [1,1,2,2,2] 0=[2,2,2,2] by decide]
          rw [sound44 hn H, sound259 hn H, eval_scale]
        · change P (left [1,1,2,2,2] 1) * P (right [1,1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node252 n))
          rw [show left [1,1,2,2,2] 1=[1,2] by decide,show right [1,1,2,2,2] 1=[3,2,2] by decide]
          rw [sound172 hn H, sound252 hn H, eval_scale]
        · change P (left [1,1,2,2,2] 2) * P (right [1,1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node271 n))
          rw [show left [1,1,2,2,2] 2=[1,1,3] by decide,show right [1,1,2,2,2] 2=[3,2] by decide]
          rw [sound271 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [1,1,2,2,2] 3) * P (right [1,1,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node275 n))
          rw [show left [1,1,2,2,2] 3=[1,1,2,3] by decide,show right [1,1,2,2,2] 3=[3] by decide]
          rw [sound275 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node277 (x : ℝ) : Row := (node260 x)
private theorem sound277 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2,2,2] = (eval (P threeBase) (P fiveBase) (node277 n)) := by
  exact (H.reverse [3,2,2,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound260 hn H)

noncomputable def node278 (x : ℝ) : Row := rowRule x [1,2,2,2,2] 0 (node276 x) ![(scale (node44 x) (node277 x)), (scale (node224 x) (node252 x)), (scale (node245 x) (node253 x)), (scale (node179 x) (node254 x))]
private theorem sound278 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,2,2] = (eval (P threeBase) (P fiveBase) (node278 n)) := by
  calc
    P [2,2,2,2,2] = _ := (congrArg P (by decide : [2,2,2,2,2] = bump [1,2,2,2,2] 0)).trans (H.raise [1,2,2,2,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node278, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,2,2,2] 0)
      · exact (sound276 hn H)
      · funext j
        fin_cases j
        · change P (left [1,2,2,2,2] 0) * P (right [1,2,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node277 n))
          rw [show left [1,2,2,2,2] 0=[2] by decide,show right [1,2,2,2,2] 0=[3,2,2,2] by decide]
          rw [sound44 hn H, sound277 hn H, eval_scale]
        · change P (left [1,2,2,2,2] 1) * P (right [1,2,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node224 n) (node252 n))
          rw [show left [1,2,2,2,2] 1=[1,3] by decide,show right [1,2,2,2,2] 1=[3,2,2] by decide]
          rw [sound224 hn H, sound252 hn H, eval_scale]
        · change P (left [1,2,2,2,2] 2) * P (right [1,2,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node253 n))
          rw [show left [1,2,2,2,2] 2=[1,2,3] by decide,show right [1,2,2,2,2] 2=[3,2] by decide]
          rw [sound253 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [1,2,2,2,2] 3) * P (right [1,2,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node254 n))
          rw [show left [1,2,2,2,2] 3=[1,2,2,3] by decide,show right [1,2,2,2,2] 3=[3] by decide]
          rw [sound254 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node279 (x : ℝ) : Row := rowRule x [2,2,2,2,2] 4 (node278 x) ![(scale (node179 x) (node277 x)), (scale (node243 x) (node252 x)), (scale (node245 x) (node247 x)), (scale (node179 x) (node260 x))]
private theorem sound279 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,2,3] = (eval (P threeBase) (P fiveBase) (node279 n)) := by
  calc
    P [2,2,2,2,3] = _ := (congrArg P (by decide : [2,2,2,2,3] = bump [2,2,2,2,2] 4)).trans (H.raise [2,2,2,2,2] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node279, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,2,2] 4)
      · exact (sound278 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2,2,2] 0) * P (right [2,2,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node277 n))
          rw [show left [2,2,2,2,2] 0=[3] by decide,show right [2,2,2,2,2] 0=[3,2,2,2] by decide]
          rw [sound179 hn H, sound277 hn H, eval_scale]
        · change P (left [2,2,2,2,2] 1) * P (right [2,2,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node252 n))
          rw [show left [2,2,2,2,2] 1=[2,3] by decide,show right [2,2,2,2,2] 1=[3,2,2] by decide]
          rw [sound243 hn H, sound252 hn H, eval_scale]
        · change P (left [2,2,2,2,2] 2) * P (right [2,2,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node247 n))
          rw [show left [2,2,2,2,2] 2=[2,2,3] by decide,show right [2,2,2,2,2] 2=[3,2] by decide]
          rw [sound247 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [2,2,2,2,2] 3) * P (right [2,2,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node260 n))
          rw [show left [2,2,2,2,2] 3=[2,2,2,3] by decide,show right [2,2,2,2,2] 3=[3] by decide]
          rw [sound260 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node280 (x : ℝ) : Row := rowRule x [2,2,2,2,2] 3 (node278 x) ![(scale (node179 x) (node277 x)), (scale (node243 x) (node252 x)), (scale (node245 x) (node247 x)), (scale (node179 x) (node260 x))]
private theorem sound280 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,3,2] = (eval (P threeBase) (P fiveBase) (node280 n)) := by
  calc
    P [2,2,2,3,2] = _ := (congrArg P (by decide : [2,2,2,3,2] = bump [2,2,2,2,2] 3)).trans (H.raise [2,2,2,2,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node280, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,2,2] 3)
      · exact (sound278 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2,2,2] 0) * P (right [2,2,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node277 n))
          rw [show left [2,2,2,2,2] 0=[3] by decide,show right [2,2,2,2,2] 0=[3,2,2,2] by decide]
          rw [sound179 hn H, sound277 hn H, eval_scale]
        · change P (left [2,2,2,2,2] 1) * P (right [2,2,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node252 n))
          rw [show left [2,2,2,2,2] 1=[2,3] by decide,show right [2,2,2,2,2] 1=[3,2,2] by decide]
          rw [sound243 hn H, sound252 hn H, eval_scale]
        · change P (left [2,2,2,2,2] 2) * P (right [2,2,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node247 n))
          rw [show left [2,2,2,2,2] 2=[2,2,3] by decide,show right [2,2,2,2,2] 2=[3,2] by decide]
          rw [sound247 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [2,2,2,2,2] 3) * P (right [2,2,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node260 n))
          rw [show left [2,2,2,2,2] 3=[2,2,2,3] by decide,show right [2,2,2,2,2] 3=[3] by decide]
          rw [sound260 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node281 (x : ℝ) : Row := rowRule x [1,1,2,2,2] 0 (node274 x) ![(scale (node44 x) (node259 x)), (scale (node172 x) (node252 x)), (scale (node245 x) (node271 x)), (scale (node179 x) (node275 x))]
private theorem sound281 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2,2,2] = (eval (P threeBase) (P fiveBase) (node281 n)) := by
  calc
    P [2,1,2,2,2] = _ := (congrArg P (by decide : [2,1,2,2,2] = bump [1,1,2,2,2] 0)).trans (H.raise [1,1,2,2,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node281, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2,2,2] 0)
      · exact (sound274 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,2,2,2] 0) * P (right [1,1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node259 n))
          rw [show left [1,1,2,2,2] 0=[2] by decide,show right [1,1,2,2,2] 0=[2,2,2,2] by decide]
          rw [sound44 hn H, sound259 hn H, eval_scale]
        · change P (left [1,1,2,2,2] 1) * P (right [1,1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node252 n))
          rw [show left [1,1,2,2,2] 1=[1,2] by decide,show right [1,1,2,2,2] 1=[3,2,2] by decide]
          rw [sound172 hn H, sound252 hn H, eval_scale]
        · change P (left [1,1,2,2,2] 2) * P (right [1,1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node271 n))
          rw [show left [1,1,2,2,2] 2=[1,1,3] by decide,show right [1,1,2,2,2] 2=[3,2] by decide]
          rw [sound271 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [1,1,2,2,2] 3) * P (right [1,1,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node275 n))
          rw [show left [1,1,2,2,2] 3=[1,1,2,3] by decide,show right [1,1,2,2,2] 3=[3] by decide]
          rw [sound275 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node282 (x : ℝ) : Row := (node281 x)
private theorem sound282 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,1,2] = (eval (P threeBase) (P fiveBase) (node282 n)) := by
  exact (H.reverse [2,2,2,1,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound281 hn H)

noncomputable def node283 (x : ℝ) : Row := rowRule x [2,2,2,1,2] 4 (node282 x) ![(scale (node179 x) (node268 x)), (scale (node243 x) (node257 x)), (scale (node194 x) (node247 x)), (scale (node179 x) (node259 x))]
private theorem sound283 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,2,1,3] = (eval (P threeBase) (P fiveBase) (node283 n)) := by
  calc
    P [2,2,2,1,3] = _ := (congrArg P (by decide : [2,2,2,1,3] = bump [2,2,2,1,2] 4)).trans (H.raise [2,2,2,1,2] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node283, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,1,2] 4)
      · exact (sound282 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2,1,2] 0) * P (right [2,2,2,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node268 n))
          rw [show left [2,2,2,1,2] 0=[3] by decide,show right [2,2,2,1,2] 0=[3,2,1,2] by decide]
          rw [sound179 hn H, sound268 hn H, eval_scale]
        · change P (left [2,2,2,1,2] 1) * P (right [2,2,2,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node257 n))
          rw [show left [2,2,2,1,2] 1=[2,3] by decide,show right [2,2,2,1,2] 1=[3,1,2] by decide]
          rw [sound243 hn H, sound257 hn H, eval_scale]
        · change P (left [2,2,2,1,2] 2) * P (right [2,2,2,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node247 n))
          rw [show left [2,2,2,1,2] 2=[2,2,3] by decide,show right [2,2,2,1,2] 2=[2,2] by decide]
          rw [sound247 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [2,2,2,1,2] 3) * P (right [2,2,2,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node259 n))
          rw [show left [2,2,2,1,2] 3=[2,2,2,2] by decide,show right [2,2,2,1,2] 3=[3] by decide]
          rw [sound259 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node284 (x : ℝ) : Row := (node266 x)
private theorem sound284 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2,1,3] = (eval (P threeBase) (P fiveBase) (node284 n)) := by
  exact (H.reverse [3,2,1,3] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound266 hn H)

noncomputable def node285 (x : ℝ) : Row := rowRule x [2,2,2,1,3] 2 (node283 x) ![(scale (node179 x) (node284 x)), (scale (node243 x) (node251 x)), (scale (node243 x) (node247 x)), (scale (node250 x) (node259 x))]
private theorem sound285 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,3,1,3] = (eval (P threeBase) (P fiveBase) (node285 n)) := by
  calc
    P [2,2,3,1,3] = _ := (congrArg P (by decide : [2,2,3,1,3] = bump [2,2,2,1,3] 2)).trans (H.raise [2,2,2,1,3] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node285, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,1,3] 2)
      · exact (sound283 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2,1,3] 0) * P (right [2,2,2,1,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node284 n))
          rw [show left [2,2,2,1,3] 0=[3] by decide,show right [2,2,2,1,3] 0=[3,2,1,3] by decide]
          rw [sound179 hn H, sound284 hn H, eval_scale]
        · change P (left [2,2,2,1,3] 1) * P (right [2,2,2,1,3] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node251 n))
          rw [show left [2,2,2,1,3] 1=[2,3] by decide,show right [2,2,2,1,3] 1=[3,1,3] by decide]
          rw [sound243 hn H, sound251 hn H, eval_scale]
        · change P (left [2,2,2,1,3] 2) * P (right [2,2,2,1,3] 2) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node247 n))
          rw [show left [2,2,2,1,3] 2=[2,2,3] by decide,show right [2,2,2,1,3] 2=[2,3] by decide]
          rw [sound247 hn H, sound243 hn H, eval_scale]; ring
        · change P (left [2,2,2,1,3] 3) * P (right [2,2,2,1,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node259 n))
          rw [show left [2,2,2,1,3] 3=[2,2,2,2] by decide,show right [2,2,2,1,3] 3=[4] by decide]
          rw [sound259 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node286 (x : ℝ) : Row := rowRule x [2,2,2,2,2] 2 (node278 x) ![(scale (node179 x) (node277 x)), (scale (node243 x) (node252 x)), (scale (node245 x) (node247 x)), (scale (node179 x) (node260 x))]
private theorem sound286 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,3,2,2] = (eval (P threeBase) (P fiveBase) (node286 n)) := by
  calc
    P [2,2,3,2,2] = _ := (congrArg P (by decide : [2,2,3,2,2] = bump [2,2,2,2,2] 2)).trans (H.raise [2,2,2,2,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node286, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,2,2] 2)
      · exact (sound278 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2,2,2] 0) * P (right [2,2,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node277 n))
          rw [show left [2,2,2,2,2] 0=[3] by decide,show right [2,2,2,2,2] 0=[3,2,2,2] by decide]
          rw [sound179 hn H, sound277 hn H, eval_scale]
        · change P (left [2,2,2,2,2] 1) * P (right [2,2,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node252 n))
          rw [show left [2,2,2,2,2] 1=[2,3] by decide,show right [2,2,2,2,2] 1=[3,2,2] by decide]
          rw [sound243 hn H, sound252 hn H, eval_scale]
        · change P (left [2,2,2,2,2] 2) * P (right [2,2,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node247 n))
          rw [show left [2,2,2,2,2] 2=[2,2,3] by decide,show right [2,2,2,2,2] 2=[3,2] by decide]
          rw [sound247 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [2,2,2,2,2] 3) * P (right [2,2,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node260 n))
          rw [show left [2,2,2,2,2] 3=[2,2,2,3] by decide,show right [2,2,2,2,2] 3=[3] by decide]
          rw [sound260 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node287 (x : ℝ) : Row := rowRule x [1,1,1,2,2] 1 (node270 x) ![(scale (node44 x) (node272 x)), (scale (node172 x) (node246 x)), (scale (node245 x) (node176 x)), (scale (node179 x) (node273 x))]
private theorem sound287 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,1,2,2] = (eval (P threeBase) (P fiveBase) (node287 n)) := by
  calc
    P [1,2,1,2,2] = _ := (congrArg P (by decide : [1,2,1,2,2] = bump [1,1,1,2,2] 1)).trans (H.raise [1,1,1,2,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node287, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,2,2] 1)
      · exact (sound270 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,2,2] 0) * P (right [1,1,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node272 n))
          rw [show left [1,1,1,2,2] 0=[2] by decide,show right [1,1,1,2,2] 0=[2,1,2,2] by decide]
          rw [sound44 hn H, sound272 hn H, eval_scale]
        · change P (left [1,1,1,2,2] 1) * P (right [1,1,1,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node246 n))
          rw [show left [1,1,1,2,2] 1=[1,2] by decide,show right [1,1,1,2,2] 1=[2,2,2] by decide]
          rw [sound172 hn H, sound246 hn H, eval_scale]
        · change P (left [1,1,1,2,2] 2) * P (right [1,1,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node176 n))
          rw [show left [1,1,1,2,2] 2=[1,1,2] by decide,show right [1,1,1,2,2] 2=[3,2] by decide]
          rw [sound176 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [1,1,1,2,2] 3) * P (right [1,1,1,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node273 n))
          rw [show left [1,1,1,2,2] 3=[1,1,1,3] by decide,show right [1,1,1,2,2] 3=[3] by decide]
          rw [sound273 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node288 (x : ℝ) : Row := (node258 x)
private theorem sound288 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,2,2] = (eval (P threeBase) (P fiveBase) (node288 n)) := by
  exact (H.reverse [3,1,2,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound258 hn H)

noncomputable def node289 (x : ℝ) : Row := rowRule x [1,2,1,2] 3 (embed 0) ![(scale (node44 x) (node257 x)), (embed ((node224 x) * (node194 x))), (scale (node179 x) (node244 x))]
private theorem sound289 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,2,1,3] = (eval (P threeBase) (P fiveBase) (node289 n)) := by
  calc
    P [1,2,1,3] = _ := (congrArg P (by decide : [1,2,1,3] = bump [1,2,1,2] 3)).trans (H.raise [1,2,1,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node289, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,1,2] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,2,1,2] 0) * P (right [1,2,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node257 n))
          rw [show left [1,2,1,2] 0=[2] by decide,show right [1,2,1,2] 0=[3,1,2] by decide]
          rw [sound44 hn H, sound257 hn H, eval_scale]
        · change P (left [1,2,1,2] 1) * P (right [1,2,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node224 n) * (node194 n)))
          rw [show left [1,2,1,2] 1=[1,3] by decide,show right [1,2,1,2] 1=[2,2] by decide]
          rw [sound224 hn H, sound194 hn H, eval_embed]
        · change P (left [1,2,1,2] 2) * P (right [1,2,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node244 n))
          rw [show left [1,2,1,2] 2=[1,2,2] by decide,show right [1,2,1,2] 2=[3] by decide]
          rw [sound244 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node290 (x : ℝ) : Row := rowRule x [1,2,1,2,2] 0 (node287 x) ![(scale (node44 x) (node288 x)), (scale (node224 x) (node246 x)), (scale (node245 x) (node244 x)), (scale (node179 x) (node289 x))]
private theorem sound290 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,1,2,2] = (eval (P threeBase) (P fiveBase) (node290 n)) := by
  calc
    P [2,2,1,2,2] = _ := (congrArg P (by decide : [2,2,1,2,2] = bump [1,2,1,2,2] 0)).trans (H.raise [1,2,1,2,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node290, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,2,1,2,2] 0)
      · exact (sound287 hn H)
      · funext j
        fin_cases j
        · change P (left [1,2,1,2,2] 0) * P (right [1,2,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node288 n))
          rw [show left [1,2,1,2,2] 0=[2] by decide,show right [1,2,1,2,2] 0=[3,1,2,2] by decide]
          rw [sound44 hn H, sound288 hn H, eval_scale]
        · change P (left [1,2,1,2,2] 1) * P (right [1,2,1,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node224 n) (node246 n))
          rw [show left [1,2,1,2,2] 1=[1,3] by decide,show right [1,2,1,2,2] 1=[2,2,2] by decide]
          rw [sound224 hn H, sound246 hn H, eval_scale]
        · change P (left [1,2,1,2,2] 2) * P (right [1,2,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node244 n))
          rw [show left [1,2,1,2,2] 2=[1,2,2] by decide,show right [1,2,1,2,2] 2=[3,2] by decide]
          rw [sound244 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [1,2,1,2,2] 3) * P (right [1,2,1,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node289 n))
          rw [show left [1,2,1,2,2] 3=[1,2,1,3] by decide,show right [1,2,1,2,2] 3=[3] by decide]
          rw [sound289 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node291 (x : ℝ) : Row := rowRule x [2,2,1,2,2] 4 (node290 x) ![(scale (node179 x) (node288 x)), (scale (node243 x) (node246 x)), (scale (node245 x) (node246 x)), (scale (node179 x) (node258 x))]
private theorem sound291 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,1,2,3] = (eval (P threeBase) (P fiveBase) (node291 n)) := by
  calc
    P [2,2,1,2,3] = _ := (congrArg P (by decide : [2,2,1,2,3] = bump [2,2,1,2,2] 4)).trans (H.raise [2,2,1,2,2] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node291, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,2,2] 4)
      · exact (sound290 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,1,2,2] 0) * P (right [2,2,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node288 n))
          rw [show left [2,2,1,2,2] 0=[3] by decide,show right [2,2,1,2,2] 0=[3,1,2,2] by decide]
          rw [sound179 hn H, sound288 hn H, eval_scale]
        · change P (left [2,2,1,2,2] 1) * P (right [2,2,1,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node246 n))
          rw [show left [2,2,1,2,2] 1=[2,3] by decide,show right [2,2,1,2,2] 1=[2,2,2] by decide]
          rw [sound243 hn H, sound246 hn H, eval_scale]
        · change P (left [2,2,1,2,2] 2) * P (right [2,2,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node246 n))
          rw [show left [2,2,1,2,2] 2=[2,2,2] by decide,show right [2,2,1,2,2] 2=[3,2] by decide]
          rw [sound246 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [2,2,1,2,2] 3) * P (right [2,2,1,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node258 n))
          rw [show left [2,2,1,2,2] 3=[2,2,1,3] by decide,show right [2,2,1,2,2] 3=[3] by decide]
          rw [sound258 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node292 (x : ℝ) : Row := rowRule x [2,2,1,2,3] 1 (node291 x) ![(scale (node179 x) (node266 x)), (scale (node243 x) (node247 x)), (scale (node265 x) (node246 x)), (scale (node250 x) (node258 x))]
private theorem sound292 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3,1,2,3] = (eval (P threeBase) (P fiveBase) (node292 n)) := by
  calc
    P [2,3,1,2,3] = _ := (congrArg P (by decide : [2,3,1,2,3] = bump [2,2,1,2,3] 1)).trans (H.raise [2,2,1,2,3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node292, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,2,3] 1)
      · exact (sound291 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,1,2,3] 0) * P (right [2,2,1,2,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node266 n))
          rw [show left [2,2,1,2,3] 0=[3] by decide,show right [2,2,1,2,3] 0=[3,1,2,3] by decide]
          rw [sound179 hn H, sound266 hn H, eval_scale]
        · change P (left [2,2,1,2,3] 1) * P (right [2,2,1,2,3] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node247 n))
          rw [show left [2,2,1,2,3] 1=[2,3] by decide,show right [2,2,1,2,3] 1=[2,2,3] by decide]
          rw [sound243 hn H, sound247 hn H, eval_scale]
        · change P (left [2,2,1,2,3] 2) * P (right [2,2,1,2,3] 2) = eval (P threeBase) (P fiveBase) (scale (node265 n) (node246 n))
          rw [show left [2,2,1,2,3] 2=[2,2,2] by decide,show right [2,2,1,2,3] 2=[3,3] by decide]
          rw [sound246 hn H, sound265 hn H, eval_scale]; ring
        · change P (left [2,2,1,2,3] 3) * P (right [2,2,1,2,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node258 n))
          rw [show left [2,2,1,2,3] 3=[2,2,1,3] by decide,show right [2,2,1,2,3] 3=[4] by decide]
          rw [sound258 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node293 (x : ℝ) : Row := rowRule x [2,2,1,2,2] 3 (node290 x) ![(scale (node179 x) (node288 x)), (scale (node243 x) (node246 x)), (scale (node245 x) (node246 x)), (scale (node179 x) (node258 x))]
private theorem sound293 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,1,3,2] = (eval (P threeBase) (P fiveBase) (node293 n)) := by
  calc
    P [2,2,1,3,2] = _ := (congrArg P (by decide : [2,2,1,3,2] = bump [2,2,1,2,2] 3)).trans (H.raise [2,2,1,2,2] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node293, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,2,2] 3)
      · exact (sound290 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,1,2,2] 0) * P (right [2,2,1,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node288 n))
          rw [show left [2,2,1,2,2] 0=[3] by decide,show right [2,2,1,2,2] 0=[3,1,2,2] by decide]
          rw [sound179 hn H, sound288 hn H, eval_scale]
        · change P (left [2,2,1,2,2] 1) * P (right [2,2,1,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node246 n))
          rw [show left [2,2,1,2,2] 1=[2,3] by decide,show right [2,2,1,2,2] 1=[2,2,2] by decide]
          rw [sound243 hn H, sound246 hn H, eval_scale]
        · change P (left [2,2,1,2,2] 2) * P (right [2,2,1,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node246 n))
          rw [show left [2,2,1,2,2] 2=[2,2,2] by decide,show right [2,2,1,2,2] 2=[3,2] by decide]
          rw [sound246 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [2,2,1,2,2] 3) * P (right [2,2,1,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node258 n))
          rw [show left [2,2,1,2,2] 3=[2,2,1,3] by decide,show right [2,2,1,2,2] 3=[3] by decide]
          rw [sound258 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node294 (x : ℝ) : Row := (node264 x)
private theorem sound294 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,3,2] = (eval (P threeBase) (P fiveBase) (node294 n)) := by
  exact (H.reverse [3,1,3,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound264 hn H)

noncomputable def node295 (x : ℝ) : ℝ := rule x [2,3] 1 0 ![(node179 x) * (node250 x)]
private theorem sound295 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,4] = (node295 n) := by
  calc
    P [2,4] = _ := (congrArg P (by decide : [2,4] = bump [2,3] 1)).trans (H.raise [2,3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node295]
      apply congrArg₂ (rule (n:ℝ) [2,3] 1)
      · rfl
      · funext j
        fin_cases j
        · change P (left [2,3] 0) * P (right [2,3] 0) = (node179 n) * (node250 n)
          rw [show left [2,3] 0=[3] by decide,show right [2,3] 0=[4] by decide]
          rw [sound179 hn H, sound250 hn H]

noncomputable def node296 (x : ℝ) : ℝ := (node295 x)
private theorem sound296 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [4,2] = (node296 n) := by
  exact (H.reverse [4,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound295 hn H)

noncomputable def node297 (x : ℝ) : Row := rowRule x [2,2,1,3] 3 (embed 0) ![(scale (node179 x) (node251 x)), (embed ((node243 x) * (node243 x))), (scale (node250 x) (node246 x))]
private theorem sound297 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,1,4] = (eval (P threeBase) (P fiveBase) (node297 n)) := by
  calc
    P [2,2,1,4] = _ := (congrArg P (by decide : [2,2,1,4] = bump [2,2,1,3] 3)).trans (H.raise [2,2,1,3] 3 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node297, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,3] 3)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [2,2,1,3] 0) * P (right [2,2,1,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node251 n))
          rw [show left [2,2,1,3] 0=[3] by decide,show right [2,2,1,3] 0=[3,1,3] by decide]
          rw [sound179 hn H, sound251 hn H, eval_scale]
        · change P (left [2,2,1,3] 1) * P (right [2,2,1,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node243 n)))
          rw [show left [2,2,1,3] 1=[2,3] by decide,show right [2,2,1,3] 1=[2,3] by decide]
          rw [sound243 hn H, eval_embed]
        · change P (left [2,2,1,3] 2) * P (right [2,2,1,3] 2) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node246 n))
          rw [show left [2,2,1,3] 2=[2,2,2] by decide,show right [2,2,1,3] 2=[4] by decide]
          rw [sound246 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node298 (x : ℝ) : Row := rowRule x [2,2,1,3,2] 1 (node293 x) ![(scale (node179 x) (node294 x)), (scale (node243 x) (node248 x)), (scale (node296 x) (node246 x)), (scale (node179 x) (node297 x))]
private theorem sound298 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3,1,3,2] = (eval (P threeBase) (P fiveBase) (node298 n)) := by
  calc
    P [2,3,1,3,2] = _ := (congrArg P (by decide : [2,3,1,3,2] = bump [2,2,1,3,2] 1)).trans (H.raise [2,2,1,3,2] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node298, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,3,2] 1)
      · exact (sound293 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,1,3,2] 0) * P (right [2,2,1,3,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node294 n))
          rw [show left [2,2,1,3,2] 0=[3] by decide,show right [2,2,1,3,2] 0=[3,1,3,2] by decide]
          rw [sound179 hn H, sound294 hn H, eval_scale]
        · change P (left [2,2,1,3,2] 1) * P (right [2,2,1,3,2] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node248 n))
          rw [show left [2,2,1,3,2] 1=[2,3] by decide,show right [2,2,1,3,2] 1=[2,3,2] by decide]
          rw [sound243 hn H, sound248 hn H, eval_scale]
        · change P (left [2,2,1,3,2] 2) * P (right [2,2,1,3,2] 2) = eval (P threeBase) (P fiveBase) (scale (node296 n) (node246 n))
          rw [show left [2,2,1,3,2] 2=[2,2,2] by decide,show right [2,2,1,3,2] 2=[4,2] by decide]
          rw [sound246 hn H, sound296 hn H, eval_scale]; ring
        · change P (left [2,2,1,3,2] 3) * P (right [2,2,1,3,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node297 n))
          rw [show left [2,2,1,3,2] 3=[2,2,1,4] by decide,show right [2,2,1,3,2] 3=[3] by decide]
          rw [sound297 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node299 (x : ℝ) : Row := rowRule x [2,2,2,1,3] 1 (node283 x) ![(scale (node179 x) (node284 x)), (scale (node243 x) (node251 x)), (scale (node243 x) (node247 x)), (scale (node250 x) (node259 x))]
private theorem sound299 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,3,2,1,3] = (eval (P threeBase) (P fiveBase) (node299 n)) := by
  calc
    P [2,3,2,1,3] = _ := (congrArg P (by decide : [2,3,2,1,3] = bump [2,2,2,1,3] 1)).trans (H.raise [2,2,2,1,3] 1 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node299, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,2,1,3] 1)
      · exact (sound283 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,2,1,3] 0) * P (right [2,2,2,1,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node284 n))
          rw [show left [2,2,2,1,3] 0=[3] by decide,show right [2,2,2,1,3] 0=[3,2,1,3] by decide]
          rw [sound179 hn H, sound284 hn H, eval_scale]
        · change P (left [2,2,2,1,3] 1) * P (right [2,2,2,1,3] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node251 n))
          rw [show left [2,2,2,1,3] 1=[2,3] by decide,show right [2,2,2,1,3] 1=[3,1,3] by decide]
          rw [sound243 hn H, sound251 hn H, eval_scale]
        · change P (left [2,2,2,1,3] 2) * P (right [2,2,2,1,3] 2) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node247 n))
          rw [show left [2,2,2,1,3] 2=[2,2,3] by decide,show right [2,2,2,1,3] 2=[2,3] by decide]
          rw [sound247 hn H, sound243 hn H, eval_scale]; ring
        · change P (left [2,2,2,1,3] 3) * P (right [2,2,2,1,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node259 n))
          rw [show left [2,2,2,1,3] 3=[2,2,2,2] by decide,show right [2,2,2,1,3] 3=[4] by decide]
          rw [sound259 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node300 (x : ℝ) : Row := rowRule x [2,1,2,2,2] 4 (node281 x) ![(scale (node179 x) (node259 x)), (scale (node194 x) (node252 x)), (scale (node245 x) (node249 x)), (scale (node179 x) (node267 x))]
private theorem sound300 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2,2,3] = (eval (P threeBase) (P fiveBase) (node300 n)) := by
  calc
    P [2,1,2,2,3] = _ := (congrArg P (by decide : [2,1,2,2,3] = bump [2,1,2,2,2] 4)).trans (H.raise [2,1,2,2,2] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node300, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,2,2] 4)
      · exact (sound281 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,2,2,2] 0) * P (right [2,1,2,2,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node259 n))
          rw [show left [2,1,2,2,2] 0=[3] by decide,show right [2,1,2,2,2] 0=[2,2,2,2] by decide]
          rw [sound179 hn H, sound259 hn H, eval_scale]
        · change P (left [2,1,2,2,2] 1) * P (right [2,1,2,2,2] 1) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node252 n))
          rw [show left [2,1,2,2,2] 1=[2,2] by decide,show right [2,1,2,2,2] 1=[3,2,2] by decide]
          rw [sound194 hn H, sound252 hn H, eval_scale]
        · change P (left [2,1,2,2,2] 2) * P (right [2,1,2,2,2] 2) = eval (P threeBase) (P fiveBase) (scale (node245 n) (node249 n))
          rw [show left [2,1,2,2,2] 2=[2,1,3] by decide,show right [2,1,2,2,2] 2=[3,2] by decide]
          rw [sound249 hn H, sound245 hn H, eval_scale]; ring
        · change P (left [2,1,2,2,2] 3) * P (right [2,1,2,2,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node267 n))
          rw [show left [2,1,2,2,2] 3=[2,1,2,3] by decide,show right [2,1,2,2,2] 3=[3] by decide]
          rw [sound267 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node301 (x : ℝ) : Row := rowRule x [2,2,3] 0 (node247 x) ![(embed ((node179 x) * (node265 x))), (embed ((node243 x) * (node250 x)))]
private theorem sound301 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2,3] = (eval (P threeBase) (P fiveBase) (node301 n)) := by
  calc
    P [3,2,3] = _ := (congrArg P (by decide : [3,2,3] = bump [2,2,3] 0)).trans (H.raise [2,2,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node301, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,3] 0)
      · exact (sound247 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,3] 0) * P (right [2,2,3] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node265 n)))
          rw [show left [2,2,3] 0=[3] by decide,show right [2,2,3] 0=[3,3] by decide]
          rw [sound179 hn H, sound265 hn H, eval_embed]
        · change P (left [2,2,3] 1) * P (right [2,2,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node243 n) * (node250 n)))
          rw [show left [2,2,3] 1=[2,3] by decide,show right [2,2,3] 1=[4] by decide]
          rw [sound243 hn H, sound250 hn H, eval_embed]

noncomputable def node302 (x : ℝ) : Row := rowRule x [2,1,2,2,3] 0 (node300 x) ![(scale (node179 x) (node260 x)), (scale (node194 x) (node301 x)), (scale (node265 x) (node249 x)), (scale (node250 x) (node267 x))]
private theorem sound302 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,2,2,3] = (eval (P threeBase) (P fiveBase) (node302 n)) := by
  calc
    P [3,1,2,2,3] = _ := (congrArg P (by decide : [3,1,2,2,3] = bump [2,1,2,2,3] 0)).trans (H.raise [2,1,2,2,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node302, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,2,3] 0)
      · exact (sound300 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,2,2,3] 0) * P (right [2,1,2,2,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node260 n))
          rw [show left [2,1,2,2,3] 0=[3] by decide,show right [2,1,2,2,3] 0=[2,2,2,3] by decide]
          rw [sound179 hn H, sound260 hn H, eval_scale]
        · change P (left [2,1,2,2,3] 1) * P (right [2,1,2,2,3] 1) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node301 n))
          rw [show left [2,1,2,2,3] 1=[2,2] by decide,show right [2,1,2,2,3] 1=[3,2,3] by decide]
          rw [sound194 hn H, sound301 hn H, eval_scale]
        · change P (left [2,1,2,2,3] 2) * P (right [2,1,2,2,3] 2) = eval (P threeBase) (P fiveBase) (scale (node265 n) (node249 n))
          rw [show left [2,1,2,2,3] 2=[2,1,3] by decide,show right [2,1,2,2,3] 2=[3,3] by decide]
          rw [sound249 hn H, sound265 hn H, eval_scale]; ring
        · change P (left [2,1,2,2,3] 3) * P (right [2,1,2,2,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node267 n))
          rw [show left [2,1,2,2,3] 3=[2,1,2,3] by decide,show right [2,1,2,2,3] 3=[4] by decide]
          rw [sound267 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node303 (x : ℝ) : Row := rowRule x [1,1,1,1,2] 2 (node208 x) ![(scale (node44 x) (node269 x)), (scale (node172 x) (node230 x)), (scale (node194 x) (node176 x)), (scale (node179 x) (node189 x))]
private theorem sound303 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,1,2] = (eval (P threeBase) (P fiveBase) (node303 n)) := by
  calc
    P [1,1,2,1,2] = _ := (congrArg P (by decide : [1,1,2,1,2] = bump [1,1,1,1,2] 2)).trans (H.raise [1,1,1,1,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node303, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,1,2] 2)
      · exact (sound208 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,1,1,2] 0) * P (right [1,1,1,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node269 n))
          rw [show left [1,1,1,1,2] 0=[2] by decide,show right [1,1,1,1,2] 0=[2,1,1,2] by decide]
          rw [sound44 hn H, sound269 hn H, eval_scale]
        · change P (left [1,1,1,1,2] 1) * P (right [1,1,1,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node230 n))
          rw [show left [1,1,1,1,2] 1=[1,2] by decide,show right [1,1,1,1,2] 1=[2,1,2] by decide]
          rw [sound172 hn H, sound230 hn H, eval_scale]
        · change P (left [1,1,1,1,2] 2) * P (right [1,1,1,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node176 n))
          rw [show left [1,1,1,1,2] 2=[1,1,2] by decide,show right [1,1,1,1,2] 2=[2,2] by decide]
          rw [sound176 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [1,1,1,1,2] 3) * P (right [1,1,1,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node189 n))
          rw [show left [1,1,1,1,2] 3=[1,1,1,2] by decide,show right [1,1,1,1,2] 3=[3] by decide]
          rw [sound189 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node304 (x : ℝ) : Row := (node272 x)
private theorem sound304 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,2,1,2] = (eval (P threeBase) (P fiveBase) (node304 n)) := by
  exact (H.reverse [2,2,1,2] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound272 hn H)

noncomputable def node305 (x : ℝ) : Row := rowRule x [1,1,1,2] 2 (embed 0) ![(scale (node44 x) (node230 x)), (embed ((node172 x) * (node194 x))), (scale (node179 x) (node176 x))]
private theorem sound305 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [1,1,2,2] = (eval (P threeBase) (P fiveBase) (node305 n)) := by
  calc
    P [1,1,2,2] = _ := (congrArg P (by decide : [1,1,2,2] = bump [1,1,1,2] 2)).trans (H.raise [1,1,1,2] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node305, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,1,2] 2)
      · exact (eval_embed _ _ _).symm
      · funext j
        fin_cases j
        · change P (left [1,1,1,2] 0) * P (right [1,1,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node230 n))
          rw [show left [1,1,1,2] 0=[2] by decide,show right [1,1,1,2] 0=[2,1,2] by decide]
          rw [sound44 hn H, sound230 hn H, eval_scale]
        · change P (left [1,1,1,2] 1) * P (right [1,1,1,2] 1) = eval (P threeBase) (P fiveBase) (embed ((node172 n) * (node194 n)))
          rw [show left [1,1,1,2] 1=[1,2] by decide,show right [1,1,1,2] 1=[2,2] by decide]
          rw [sound172 hn H, sound194 hn H, eval_embed]
        · change P (left [1,1,1,2] 2) * P (right [1,1,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node176 n))
          rw [show left [1,1,1,2] 2=[1,1,2] by decide,show right [1,1,1,2] 2=[3] by decide]
          rw [sound176 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node306 (x : ℝ) : Row := rowRule x [1,1,2,1,2] 0 (node303 x) ![(scale (node44 x) (node304 x)), (scale (node172 x) (node257 x)), (scale (node194 x) (node271 x)), (scale (node179 x) (node305 x))]
private theorem sound306 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2,1,2] = (eval (P threeBase) (P fiveBase) (node306 n)) := by
  calc
    P [2,1,2,1,2] = _ := (congrArg P (by decide : [2,1,2,1,2] = bump [1,1,2,1,2] 0)).trans (H.raise [1,1,2,1,2] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node306, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [1,1,2,1,2] 0)
      · exact (sound303 hn H)
      · funext j
        fin_cases j
        · change P (left [1,1,2,1,2] 0) * P (right [1,1,2,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node44 n) (node304 n))
          rw [show left [1,1,2,1,2] 0=[2] by decide,show right [1,1,2,1,2] 0=[2,2,1,2] by decide]
          rw [sound44 hn H, sound304 hn H, eval_scale]
        · change P (left [1,1,2,1,2] 1) * P (right [1,1,2,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node172 n) (node257 n))
          rw [show left [1,1,2,1,2] 1=[1,2] by decide,show right [1,1,2,1,2] 1=[3,1,2] by decide]
          rw [sound172 hn H, sound257 hn H, eval_scale]
        · change P (left [1,1,2,1,2] 2) * P (right [1,1,2,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node271 n))
          rw [show left [1,1,2,1,2] 2=[1,1,3] by decide,show right [1,1,2,1,2] 2=[2,2] by decide]
          rw [sound271 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [1,1,2,1,2] 3) * P (right [1,1,2,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node305 n))
          rw [show left [1,1,2,1,2] 3=[1,1,2,2] by decide,show right [1,1,2,1,2] 3=[3] by decide]
          rw [sound305 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node307 (x : ℝ) : Row := rowRule x [2,1,2,1,2] 4 (node306 x) ![(scale (node179 x) (node304 x)), (scale (node194 x) (node257 x)), (scale (node194 x) (node249 x)), (scale (node179 x) (node272 x))]
private theorem sound307 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,2,1,3] = (eval (P threeBase) (P fiveBase) (node307 n)) := by
  calc
    P [2,1,2,1,3] = _ := (congrArg P (by decide : [2,1,2,1,3] = bump [2,1,2,1,2] 4)).trans (H.raise [2,1,2,1,2] 4 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node307, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,1,2] 4)
      · exact (sound306 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,2,1,2] 0) * P (right [2,1,2,1,2] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node304 n))
          rw [show left [2,1,2,1,2] 0=[3] by decide,show right [2,1,2,1,2] 0=[2,2,1,2] by decide]
          rw [sound179 hn H, sound304 hn H, eval_scale]
        · change P (left [2,1,2,1,2] 1) * P (right [2,1,2,1,2] 1) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node257 n))
          rw [show left [2,1,2,1,2] 1=[2,2] by decide,show right [2,1,2,1,2] 1=[3,1,2] by decide]
          rw [sound194 hn H, sound257 hn H, eval_scale]
        · change P (left [2,1,2,1,2] 2) * P (right [2,1,2,1,2] 2) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node249 n))
          rw [show left [2,1,2,1,2] 2=[2,1,3] by decide,show right [2,1,2,1,2] 2=[2,2] by decide]
          rw [sound249 hn H, sound194 hn H, eval_scale]; ring
        · change P (left [2,1,2,1,2] 3) * P (right [2,1,2,1,2] 3) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node272 n))
          rw [show left [2,1,2,1,2] 3=[2,1,2,2] by decide,show right [2,1,2,1,2] 3=[3] by decide]
          rw [sound272 hn H, sound179 hn H, eval_scale]; ring

noncomputable def node308 (x : ℝ) : Row := rowRule x [2,1,2,1,3] 2 (node307 x) ![(scale (node179 x) (node258 x)), (scale (node194 x) (node251 x)), (scale (node243 x) (node249 x)), (scale (node250 x) (node272 x))]
private theorem sound308 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,3,1,3] = (eval (P threeBase) (P fiveBase) (node308 n)) := by
  calc
    P [2,1,3,1,3] = _ := (congrArg P (by decide : [2,1,3,1,3] = bump [2,1,2,1,3] 2)).trans (H.raise [2,1,2,1,3] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node308, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,2,1,3] 2)
      · exact (sound307 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,2,1,3] 0) * P (right [2,1,2,1,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node258 n))
          rw [show left [2,1,2,1,3] 0=[3] by decide,show right [2,1,2,1,3] 0=[2,2,1,3] by decide]
          rw [sound179 hn H, sound258 hn H, eval_scale]
        · change P (left [2,1,2,1,3] 1) * P (right [2,1,2,1,3] 1) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node251 n))
          rw [show left [2,1,2,1,3] 1=[2,2] by decide,show right [2,1,2,1,3] 1=[3,1,3] by decide]
          rw [sound194 hn H, sound251 hn H, eval_scale]
        · change P (left [2,1,2,1,3] 2) * P (right [2,1,2,1,3] 2) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node249 n))
          rw [show left [2,1,2,1,3] 2=[2,1,3] by decide,show right [2,1,2,1,3] 2=[2,3] by decide]
          rw [sound249 hn H, sound243 hn H, eval_scale]; ring
        · change P (left [2,1,2,1,3] 3) * P (right [2,1,2,1,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node272 n))
          rw [show left [2,1,2,1,3] 3=[2,1,2,2] by decide,show right [2,1,2,1,3] 3=[4] by decide]
          rw [sound272 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node309 (x : ℝ) : Row := rowRule x [3,1,3] 2 (node251 x) ![(embed ((node250 x) * (node243 x))), (embed ((node245 x) * (node250 x)))]
private theorem sound309 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,4] = (eval (P threeBase) (P fiveBase) (node309 n)) := by
  calc
    P [3,1,4] = _ := (congrArg P (by decide : [3,1,4] = bump [3,1,3] 2)).trans (H.raise [3,1,3] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node309, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [3,1,3] 2)
      · exact (sound251 hn H)
      · funext j
        fin_cases j
        · change P (left [3,1,3] 0) * P (right [3,1,3] 0) = eval (P threeBase) (P fiveBase) (embed ((node250 n) * (node243 n)))
          rw [show left [3,1,3] 0=[4] by decide,show right [3,1,3] 0=[2,3] by decide]
          rw [sound250 hn H, sound243 hn H, eval_embed]
        · change P (left [3,1,3] 1) * P (right [3,1,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node245 n) * (node250 n)))
          rw [show left [3,1,3] 1=[3,2] by decide,show right [3,1,3] 1=[4] by decide]
          rw [sound245 hn H, sound250 hn H, eval_embed]

noncomputable def node310 (x : ℝ) : Row := (node309 x)
private theorem sound310 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [4,1,3] = (eval (P threeBase) (P fiveBase) (node310 n)) := by
  exact (H.reverse [4,1,3] (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans (sound309 hn H)

noncomputable def node311 (x : ℝ) : Row := rowRule x [2,1,3] 2 (node249 x) ![(embed ((node179 x) * (node243 x))), (embed ((node194 x) * (node250 x)))]
private theorem sound311 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [2,1,4] = (eval (P threeBase) (P fiveBase) (node311 n)) := by
  calc
    P [2,1,4] = _ := (congrArg P (by decide : [2,1,4] = bump [2,1,3] 2)).trans (H.raise [2,1,3] 2 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node311, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,3] 2)
      · exact (sound249 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,3] 0) * P (right [2,1,3] 0) = eval (P threeBase) (P fiveBase) (embed ((node179 n) * (node243 n)))
          rw [show left [2,1,3] 0=[3] by decide,show right [2,1,3] 0=[2,3] by decide]
          rw [sound179 hn H, sound243 hn H, eval_embed]
        · change P (left [2,1,3] 1) * P (right [2,1,3] 1) = eval (P threeBase) (P fiveBase) (embed ((node194 n) * (node250 n)))
          rw [show left [2,1,3] 1=[2,2] by decide,show right [2,1,3] 1=[4] by decide]
          rw [sound194 hn H, sound250 hn H, eval_embed]

noncomputable def node312 (x : ℝ) : Row := rowRule x [2,1,3,1,3] 0 (node308 x) ![(scale (node179 x) (node264 x)), (scale (node194 x) (node310 x)), (scale (node243 x) (node311 x)), (scale (node250 x) (node262 x))]
private theorem sound312 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,1,3,1,3] = (eval (P threeBase) (P fiveBase) (node312 n)) := by
  calc
    P [3,1,3,1,3] = _ := (congrArg P (by decide : [3,1,3,1,3] = bump [2,1,3,1,3] 0)).trans (H.raise [2,1,3,1,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node312, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,1,3,1,3] 0)
      · exact (sound308 hn H)
      · funext j
        fin_cases j
        · change P (left [2,1,3,1,3] 0) * P (right [2,1,3,1,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node264 n))
          rw [show left [2,1,3,1,3] 0=[3] by decide,show right [2,1,3,1,3] 0=[2,3,1,3] by decide]
          rw [sound179 hn H, sound264 hn H, eval_scale]
        · change P (left [2,1,3,1,3] 1) * P (right [2,1,3,1,3] 1) = eval (P threeBase) (P fiveBase) (scale (node194 n) (node310 n))
          rw [show left [2,1,3,1,3] 1=[2,2] by decide,show right [2,1,3,1,3] 1=[4,1,3] by decide]
          rw [sound194 hn H, sound310 hn H, eval_scale]
        · change P (left [2,1,3,1,3] 2) * P (right [2,1,3,1,3] 2) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node311 n))
          rw [show left [2,1,3,1,3] 2=[2,1,4] by decide,show right [2,1,3,1,3] 2=[2,3] by decide]
          rw [sound311 hn H, sound243 hn H, eval_scale]; ring
        · change P (left [2,1,3,1,3] 3) * P (right [2,1,3,1,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node262 n))
          rw [show left [2,1,3,1,3] 3=[2,1,3,2] by decide,show right [2,1,3,1,3] 3=[4] by decide]
          rw [sound262 hn H, sound250 hn H, eval_scale]; ring

noncomputable def node313 (x : ℝ) : Row := rowRule x [2,2,1,2,3] 0 (node291 x) ![(scale (node179 x) (node266 x)), (scale (node243 x) (node247 x)), (scale (node265 x) (node246 x)), (scale (node250 x) (node258 x))]
private theorem sound313 {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) : P [3,2,1,2,3] = (eval (P threeBase) (P fiveBase) (node313 n)) := by
  calc
    P [3,2,1,2,3] = _ := (congrArg P (by decide : [3,2,1,2,3] = bump [2,2,1,2,3] 0)).trans (H.raise [2,2,1,2,3] 0 (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
    _ = _ := by
      rw [node313, eval_rule]
      apply congrArg₂ (rule (n:ℝ) [2,2,1,2,3] 0)
      · exact (sound291 hn H)
      · funext j
        fin_cases j
        · change P (left [2,2,1,2,3] 0) * P (right [2,2,1,2,3] 0) = eval (P threeBase) (P fiveBase) (scale (node179 n) (node266 n))
          rw [show left [2,2,1,2,3] 0=[3] by decide,show right [2,2,1,2,3] 0=[3,1,2,3] by decide]
          rw [sound179 hn H, sound266 hn H, eval_scale]
        · change P (left [2,2,1,2,3] 1) * P (right [2,2,1,2,3] 1) = eval (P threeBase) (P fiveBase) (scale (node243 n) (node247 n))
          rw [show left [2,2,1,2,3] 1=[2,3] by decide,show right [2,2,1,2,3] 1=[2,2,3] by decide]
          rw [sound243 hn H, sound247 hn H, eval_scale]
        · change P (left [2,2,1,2,3] 2) * P (right [2,2,1,2,3] 2) = eval (P threeBase) (P fiveBase) (scale (node265 n) (node246 n))
          rw [show left [2,2,1,2,3] 2=[2,2,2] by decide,show right [2,2,1,2,3] 2=[3,3] by decide]
          rw [sound246 hn H, sound265 hn H, eval_scale]; ring
        · change P (left [2,2,1,2,3] 3) * P (right [2,2,1,2,3] 3) = eval (P threeBase) (P fiveBase) (scale (node250 n) (node258 n))
          rw [show left [2,2,1,2,3] 3=[2,2,1,3] by decide,show right [2,2,1,2,3] 3=[4] by decide]
          rw [sound258 hn H, sound250 hn H, eval_scale]; ring

/-- All needed path shifts, including dependencies, with their three evaluated coordinates. -/
noncomputable def vertices (n : ℕ) : List (Shift × Row) :=
  [([0], (embed (node0 n))),
   ([-1], (embed (node1 n))),
   ([-1,-1], (embed (node2 n))),
   ([-1,0], (embed (node3 n))),
   ([-4,-4,-4], (node4 n)),
   ([-3], (embed (node5 n))),
   ([-4,-3], (embed (node6 n))),
   ([-3,-4], (embed (node7 n))),
   ([-4,-4,-3], (node8 n)),
   ([-2], (embed (node9 n))),
   ([-3,-3], (embed (node10 n))),
   ([-4,-3,-3], (node11 n)),
   ([-3,-2], (embed (node12 n))),
   ([-2,-3], (embed (node13 n))),
   ([-4,-2], (embed (node14 n))),
   ([-3,-3,-3], (node15 n)),
   ([-3,-3,-2], (node16 n)),
   ([-2,-2], (embed (node17 n))),
   ([-3,-2,-2], (node18 n)),
   ([-2,-1], (embed (node19 n))),
   ([-1,-2], (embed (node20 n))),
   ([-3,-1], (embed (node21 n))),
   ([-2,-2,-2], (node22 n)),
   ([-2,-2,-1], (node23 n)),
   ([-2,-1,-1], (node24 n)),
   ([0,-1], (embed (node25 n))),
   ([-2,0], (embed (node26 n))),
   ([-1,-1,-1], (node27 n)),
   ([-1,-1,0], (node28 n)),
   ([-1,0,-1], (node29 n)),
   ([-1,-2,-1], (node30 n)),
   ([-1,-2,0], (node31 n)),
   ([1], (embed (node32 n))),
   ([0,-2,0], (node33 n)),
   ([0,0], (embed (node34 n))),
   ([0,1], (embed (node35 n))),
   ([-1,0,0], (node36 n)),
   ([1,0], (embed (node37 n))),
   ([-1,1], (embed (node38 n))),
   ([0,0,0], (node39 n)),
   ([0,0,1], (node40 n)),
   ([0,1,0], (node41 n)),
   ([0,-1,0], (node42 n)),
   ([0,-1,1], (node43 n)),
   ([2], (embed (node44 n))),
   ([1,-1,1], (node45 n)),
   ([0,-1,-1], (node46 n)),
   ([-2,-1,0], (node47 n)),
   ([-2,-1,-1,0], (node48 n)),
   ([-2,-1,0,-1], (node49 n)),
   ([-2,0,-1,-1], (node50 n)),
   ([0,-2,-1], (node51 n)),
   ([-1,-1,-2,0], (node52 n)),
   ([-1,-1,-1,-1], (node53 n)),
   ([-1,-1,-1,0], (node54 n)),
   ([-1,-1,0,-1], (node55 n)),
   ([-1,-2,0,-1], (node56 n)),
   ([-1,0,-2,-1], (node57 n)),
   ([-1,0,-2,0], (node58 n)),
   ([0,-2,-1,0], (node59 n)),
   ([-1,-2,-1,0], (node60 n)),
   ([0,-1,-2,-1], (node61 n)),
   ([-2,-2,-2,-2,-2], (node62 n)),
   ([-1,-2,-2], (node63 n)),
   ([-2,-2,-2,-1], (node64 n)),
   ([-1,-2,-2,-2], (node65 n)),
   ([-2,-2,-2,-2,-1], (node66 n)),
   ([-1,-2,-2,-1], (node67 n)),
   ([-2,-2,-2,-1,-1], (node68 n)),
   ([-2,-2,0], (node69 n)),
   ([-1,-2,-1,-1], (node70 n)),
   ([-2,-2,-2,0], (node71 n)),
   ([-2,-2,-1,-1,-1], (node72 n)),
   ([-2,-2,-1,0], (node73 n)),
   ([-2,-1,-1,-1,-1], (node74 n)),
   ([0,-1,-1,-1], (node75 n)),
   ([-1,-1,-1,-1,-1], (node76 n)),
   ([-1,-1,-1,-1,0], (node77 n)),
   ([-1,-1,-1,0,-1], (node78 n)),
   ([-1,-2,-1,-1,-1], (node79 n)),
   ([-1,-1,-1,-2,-1], (node80 n)),
   ([-1,-1,-1,-2,0], (node81 n)),
   ([0,-1,-2,0], (node82 n)),
   ([-1,-1,0,-2,0], (node83 n)),
   ([-1,-1,0,-1,-1], (node84 n)),
   ([-2,-1,-2,-1,-1], (node85 n)),
   ([0,-2,-1,-1], (node86 n)),
   ([-2,-1,-2,0], (node87 n)),
   ([-1,-1,-2,-1,-1], (node88 n)),
   ([-1,-1,-2,-1,0], (node89 n)),
   ([-1,0,-2,-1,0], (node90 n)),
   ([-1,-1,-2,0,-1], (node91 n)),
   ([0,-2,0,-1], (node92 n)),
   ([1,-1], (embed (node93 n))),
   ([-1,-1,-2,1], (node94 n)),
   ([-1,0,-2,0,-1], (node95 n)),
   ([-1,0,-1,-2,0], (node96 n)),
   ([-1,-2,-1,-1,0], (node97 n)),
   ([0,-2,-1,-1,0], (node98 n)),
   ([-2,-2,-1,-2,-1], (node99 n)),
   ([-1,-1,-2,-1], (node100 n)),
   ([-2,-2,-1,-1], (node101 n)),
   ([-1,-2,-1,-2,-1], (node102 n)),
   ([-1,-2,-1,-2,0], (node103 n)),
   ([-1,-2,0,-2,0], (node104 n)),
   ([0,-2,1], (node105 n)),
   ([1,-2,0], (node106 n)),
   ([-1,-2,1], (node107 n)),
   ([0,-2,0,-2,0], (node108 n)),
   ([0,-1,-2,-1,0], (node109 n)),
   ([1,0,0], (node110 n)),
   ([-1,0,1], (node111 n)),
   ([-1,0,0,1], (node112 n)),
   ([-1,0,1,0], (node113 n)),
   ([-1,1,0,0], (node114 n)),
   ([1,-1,0], (node115 n)),
   ([0,0,-1,1], (node116 n)),
   ([0,0,0,0], (node117 n)),
   ([0,0,0,1], (node118 n)),
   ([0,0,1,0], (node119 n)),
   ([0,-1,1,0], (node120 n)),
   ([0,1,-1,0], (node121 n)),
   ([0,1,-1,1], (node122 n)),
   ([1,1], (embed (node123 n))),
   ([1,-1,0,1], (node124 n)),
   ([0,-1,0,1], (node125 n)),
   ([1,0,-1,0], (node126 n)),
   ([0,-1,-1,0], (node127 n)),
   ([-1,-1,-1,0,0], (node128 n)),
   ([-1,-1,1], (node129 n)),
   ([0,-1,0,0], (node130 n)),
   ([-1,-1,-1,1], (node131 n)),
   ([-1,-1,0,0,0], (node132 n)),
   ([-1,-1,0,1], (node133 n)),
   ([-1,0,0,0,0], (node134 n)),
   ([1,0,0,0], (node135 n)),
   ([0,0,0,0,0], (node136 n)),
   ([0,0,0,0,1], (node137 n)),
   ([0,0,0,1,0], (node138 n)),
   ([0,-1,0,0,0], (node139 n)),
   ([0,0,0,-1,0], (node140 n)),
   ([0,0,0,-1,1], (node141 n)),
   ([1,0,-1,1], (node142 n)),
   ([0,0,1,-1,1], (node143 n)),
   ([0,0,1,0,0], (node144 n)),
   ([-1,0,-1,0,0], (node145 n)),
   ([1,-1,0,0], (node146 n)),
   ([-1,0,-1,1], (node147 n)),
   ([0,0,-1,0,0], (node148 n)),
   ([0,0,-1,0,1], (node149 n)),
   ([0,1,-1,0,1], (node150 n)),
   ([0,0,-1,1,0], (node151 n)),
   ([1,-1,1,0], (node152 n)),
   ([0,2], (embed (node153 n))),
   ([2,0], (embed (node154 n))),
   ([0,0,-1,2], (node155 n)),
   ([0,1,-1,1,0], (node156 n)),
   ([0,1,0,-1,1], (node157 n)),
   ([0,-1,0,0,1], (node158 n)),
   ([1,0,1], (node159 n)),
   ([1,-1,0,0,1], (node160 n)),
   ([-1,-1,0,-1,0], (node161 n)),
   ([0,0,-1,0], (node162 n)),
   ([-1,-1,0,0], (node163 n)),
   ([0,-1,0,-1,0], (node164 n)),
   ([0,-1,0,-1,1], (node165 n)),
   ([0,-1,1,-1,1], (node166 n)),
   ([1,-1,2], (node167 n)),
   ([2,-1,1], (node168 n)),
   ([0,-1,2], (node169 n)),
   ([1,-1,1,-1,1], (node170 n)),
   ([1,0,-1,0,1], (node171 n)),
   ([1,2], (embed (node172 n))),
   ([0,1,1], (node173 n)),
   ([2,1], (embed (node174 n))),
   ([1,1,1], (node175 n)),
   ([1,1,2], (node176 n)),
   ([1,2,1], (node177 n)),
   ([1,0,2], (node178 n)),
   ([3], (embed (node179 n))),
   ([2,0,2], (node180 n)),
   ([2,1,1], (node181 n)),
   ([0,1,2], (node182 n)),
   ([0,1,1,2], (node183 n)),
   ([0,1,2,1], (node184 n)),
   ([0,2,1,1], (node185 n)),
   ([2,0,1], (node186 n)),
   ([1,1,0,2], (node187 n)),
   ([1,1,1,1], (node188 n)),
   ([1,1,1,2], (node189 n)),
   ([1,1,2,1], (node190 n)),
   ([1,0,2,1], (node191 n)),
   ([1,2,0,1], (node192 n)),
   ([1,2,0,2], (node193 n)),
   ([2,2], (embed (node194 n))),
   ([2,0,1,2], (node195 n)),
   ([1,0,1,2], (node196 n)),
   ([2,1,0,1], (node197 n)),
   ([1,0,0,1], (node198 n)),
   ([0,0,0,1,1], (node199 n)),
   ([0,0,2], (node200 n)),
   ([1,0,1,1], (node201 n)),
   ([0,0,0,2], (node202 n)),
   ([0,0,1,1,1], (node203 n)),
   ([0,0,1,2], (node204 n)),
   ([0,1,1,1,1], (node205 n)),
   ([2,1,1,1], (node206 n)),
   ([1,1,1,1,1], (node207 n)),
   ([1,1,1,1,2], (node208 n)),
   ([1,1,1,2,1], (node209 n)),
   ([1,0,1,1,1], (node210 n)),
   ([1,1,1,0,1], (node211 n)),
   ([1,1,1,0,2], (node212 n)),
   ([2,1,0,2], (node213 n)),
   ([1,1,2,0,2], (node214 n)),
   ([1,1,2,1,1], (node215 n)),
   ([0,1,0,1,1], (node216 n)),
   ([2,0,1,1], (node217 n)),
   ([0,1,0,2], (node218 n)),
   ([1,1,0,1,1], (node219 n)),
   ([1,1,0,1,2], (node220 n)),
   ([1,2,0,1,2], (node221 n)),
   ([1,1,0,2,1], (node222 n)),
   ([2,0,2,1], (node223 n)),
   ([1,3], (embed (node224 n))),
   ([3,1], (embed (node225 n))),
   ([1,1,0,3], (node226 n)),
   ([1,2,0,2,1], (node227 n)),
   ([1,2,1,0,2], (node228 n)),
   ([1,0,1,1,2], (node229 n)),
   ([2,1,2], (node230 n)),
   ([2,0,1,1,2], (node231 n)),
   ([0,0,1,0,1], (node232 n)),
   ([1,1,0,1], (node233 n)),
   ([0,0,1,1], (node234 n)),
   ([1,0,1,0,1], (node235 n)),
   ([1,0,1,0,2], (node236 n)),
   ([1,0,2,0,2], (node237 n)),
   ([2,0,3], (node238 n)),
   ([3,0,2], (node239 n)),
   ([1,0,3], (node240 n)),
   ([2,0,2,0,2], (node241 n)),
   ([2,1,0,1,2], (node242 n)),
   ([2,3], (embed (node243 n))),
   ([1,2,2], (node244 n)),
   ([3,2], (embed (node245 n))),
   ([2,2,2], (node246 n)),
   ([2,2,3], (node247 n)),
   ([2,3,2], (node248 n)),
   ([2,1,3], (node249 n)),
   ([4], (embed (node250 n))),
   ([3,1,3], (node251 n)),
   ([3,2,2], (node252 n)),
   ([1,2,3], (node253 n)),
   ([1,2,2,3], (node254 n)),
   ([1,2,3,2], (node255 n)),
   ([1,3,2,2], (node256 n)),
   ([3,1,2], (node257 n)),
   ([2,2,1,3], (node258 n)),
   ([2,2,2,2], (node259 n)),
   ([2,2,2,3], (node260 n)),
   ([2,2,3,2], (node261 n)),
   ([2,1,3,2], (node262 n)),
   ([2,3,1,2], (node263 n)),
   ([2,3,1,3], (node264 n)),
   ([3,3], (embed (node265 n))),
   ([3,1,2,3], (node266 n)),
   ([2,1,2,3], (node267 n)),
   ([3,2,1,2], (node268 n)),
   ([2,1,1,2], (node269 n)),
   ([1,1,1,2,2], (node270 n)),
   ([1,1,3], (node271 n)),
   ([2,1,2,2], (node272 n)),
   ([1,1,1,3], (node273 n)),
   ([1,1,2,2,2], (node274 n)),
   ([1,1,2,3], (node275 n)),
   ([1,2,2,2,2], (node276 n)),
   ([3,2,2,2], (node277 n)),
   ([2,2,2,2,2], (node278 n)),
   ([2,2,2,2,3], (node279 n)),
   ([2,2,2,3,2], (node280 n)),
   ([2,1,2,2,2], (node281 n)),
   ([2,2,2,1,2], (node282 n)),
   ([2,2,2,1,3], (node283 n)),
   ([3,2,1,3], (node284 n)),
   ([2,2,3,1,3], (node285 n)),
   ([2,2,3,2,2], (node286 n)),
   ([1,2,1,2,2], (node287 n)),
   ([3,1,2,2], (node288 n)),
   ([1,2,1,3], (node289 n)),
   ([2,2,1,2,2], (node290 n)),
   ([2,2,1,2,3], (node291 n)),
   ([2,3,1,2,3], (node292 n)),
   ([2,2,1,3,2], (node293 n)),
   ([3,1,3,2], (node294 n)),
   ([2,4], (embed (node295 n))),
   ([4,2], (embed (node296 n))),
   ([2,2,1,4], (node297 n)),
   ([2,3,1,3,2], (node298 n)),
   ([2,3,2,1,3], (node299 n)),
   ([2,1,2,2,3], (node300 n)),
   ([3,2,3], (node301 n)),
   ([3,1,2,2,3], (node302 n)),
   ([1,1,2,1,2], (node303 n)),
   ([2,2,1,2], (node304 n)),
   ([1,1,2,2], (node305 n)),
   ([2,1,2,1,2], (node306 n)),
   ([2,1,2,1,3], (node307 n)),
   ([2,1,3,1,3], (node308 n)),
   ([3,1,4], (node309 n)),
   ([4,1,3], (node310 n)),
   ([2,1,4], (node311 n)),
   ([3,1,3,1,3], (node312 n)),
   ([3,2,1,2,3], (node313 n))]

/-- Every generated arithmetic expression represents the corresponding path, once
the three elementary path identities have been established for the integral. -/
theorem vertices_correct {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) :
    ∀ e ∈ vertices n, P e.1 = eval (P threeBase) (P fiveBase) e.2 := by
  unfold vertices
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨(sound0 hn H).trans (eval_embed _ _ _).symm,
    (sound1 hn H).trans (eval_embed _ _ _).symm,
    (sound2 hn H).trans (eval_embed _ _ _).symm,
    (sound3 hn H).trans (eval_embed _ _ _).symm,
    (sound4 hn H),
    (sound5 hn H).trans (eval_embed _ _ _).symm,
    (sound6 hn H).trans (eval_embed _ _ _).symm,
    (sound7 hn H).trans (eval_embed _ _ _).symm,
    (sound8 hn H),
    (sound9 hn H).trans (eval_embed _ _ _).symm,
    (sound10 hn H).trans (eval_embed _ _ _).symm,
    (sound11 hn H),
    (sound12 hn H).trans (eval_embed _ _ _).symm,
    (sound13 hn H).trans (eval_embed _ _ _).symm,
    (sound14 hn H).trans (eval_embed _ _ _).symm,
    (sound15 hn H),
    (sound16 hn H),
    (sound17 hn H).trans (eval_embed _ _ _).symm,
    (sound18 hn H),
    (sound19 hn H).trans (eval_embed _ _ _).symm,
    (sound20 hn H).trans (eval_embed _ _ _).symm,
    (sound21 hn H).trans (eval_embed _ _ _).symm,
    (sound22 hn H),
    (sound23 hn H),
    (sound24 hn H),
    (sound25 hn H).trans (eval_embed _ _ _).symm,
    (sound26 hn H).trans (eval_embed _ _ _).symm,
    (sound27 hn H),
    (sound28 hn H),
    (sound29 hn H),
    (sound30 hn H),
    (sound31 hn H),
    (sound32 hn H).trans (eval_embed _ _ _).symm,
    (sound33 hn H),
    (sound34 hn H).trans (eval_embed _ _ _).symm,
    (sound35 hn H).trans (eval_embed _ _ _).symm,
    (sound36 hn H),
    (sound37 hn H).trans (eval_embed _ _ _).symm,
    (sound38 hn H).trans (eval_embed _ _ _).symm,
    (sound39 hn H),
    (sound40 hn H),
    (sound41 hn H),
    (sound42 hn H),
    (sound43 hn H),
    (sound44 hn H).trans (eval_embed _ _ _).symm,
    (sound45 hn H),
    (sound46 hn H),
    (sound47 hn H),
    (sound48 hn H),
    (sound49 hn H),
    (sound50 hn H),
    (sound51 hn H),
    (sound52 hn H),
    (sound53 hn H),
    (sound54 hn H),
    (sound55 hn H),
    (sound56 hn H),
    (sound57 hn H),
    (sound58 hn H),
    (sound59 hn H),
    (sound60 hn H),
    (sound61 hn H),
    (sound62 hn H),
    (sound63 hn H),
    (sound64 hn H),
    (sound65 hn H),
    (sound66 hn H),
    (sound67 hn H),
    (sound68 hn H),
    (sound69 hn H),
    (sound70 hn H),
    (sound71 hn H),
    (sound72 hn H),
    (sound73 hn H),
    (sound74 hn H),
    (sound75 hn H),
    (sound76 hn H),
    (sound77 hn H),
    (sound78 hn H),
    (sound79 hn H),
    (sound80 hn H),
    (sound81 hn H),
    (sound82 hn H),
    (sound83 hn H),
    (sound84 hn H),
    (sound85 hn H),
    (sound86 hn H),
    (sound87 hn H),
    (sound88 hn H),
    (sound89 hn H),
    (sound90 hn H),
    (sound91 hn H),
    (sound92 hn H),
    (sound93 hn H).trans (eval_embed _ _ _).symm,
    (sound94 hn H),
    (sound95 hn H),
    (sound96 hn H),
    (sound97 hn H),
    (sound98 hn H),
    (sound99 hn H),
    (sound100 hn H),
    (sound101 hn H),
    (sound102 hn H),
    (sound103 hn H),
    (sound104 hn H),
    (sound105 hn H),
    (sound106 hn H),
    (sound107 hn H),
    (sound108 hn H),
    (sound109 hn H),
    (sound110 hn H),
    (sound111 hn H),
    (sound112 hn H),
    (sound113 hn H),
    (sound114 hn H),
    (sound115 hn H),
    (sound116 hn H),
    (sound117 hn H),
    (sound118 hn H),
    (sound119 hn H),
    (sound120 hn H),
    (sound121 hn H),
    (sound122 hn H),
    (sound123 hn H).trans (eval_embed _ _ _).symm,
    (sound124 hn H),
    (sound125 hn H),
    (sound126 hn H),
    (sound127 hn H),
    (sound128 hn H),
    (sound129 hn H),
    (sound130 hn H),
    (sound131 hn H),
    (sound132 hn H),
    (sound133 hn H),
    (sound134 hn H),
    (sound135 hn H),
    (sound136 hn H),
    (sound137 hn H),
    (sound138 hn H),
    (sound139 hn H),
    (sound140 hn H),
    (sound141 hn H),
    (sound142 hn H),
    (sound143 hn H),
    (sound144 hn H),
    (sound145 hn H),
    (sound146 hn H),
    (sound147 hn H),
    (sound148 hn H),
    (sound149 hn H),
    (sound150 hn H),
    (sound151 hn H),
    (sound152 hn H),
    (sound153 hn H).trans (eval_embed _ _ _).symm,
    (sound154 hn H).trans (eval_embed _ _ _).symm,
    (sound155 hn H),
    (sound156 hn H),
    (sound157 hn H),
    (sound158 hn H),
    (sound159 hn H),
    (sound160 hn H),
    (sound161 hn H),
    (sound162 hn H),
    (sound163 hn H),
    (sound164 hn H),
    (sound165 hn H),
    (sound166 hn H),
    (sound167 hn H),
    (sound168 hn H),
    (sound169 hn H),
    (sound170 hn H),
    (sound171 hn H),
    (sound172 hn H).trans (eval_embed _ _ _).symm,
    (sound173 hn H),
    (sound174 hn H).trans (eval_embed _ _ _).symm,
    (sound175 hn H),
    (sound176 hn H),
    (sound177 hn H),
    (sound178 hn H),
    (sound179 hn H).trans (eval_embed _ _ _).symm,
    (sound180 hn H),
    (sound181 hn H),
    (sound182 hn H),
    (sound183 hn H),
    (sound184 hn H),
    (sound185 hn H),
    (sound186 hn H),
    (sound187 hn H),
    (sound188 hn H),
    (sound189 hn H),
    (sound190 hn H),
    (sound191 hn H),
    (sound192 hn H),
    (sound193 hn H),
    (sound194 hn H).trans (eval_embed _ _ _).symm,
    (sound195 hn H),
    (sound196 hn H),
    (sound197 hn H),
    (sound198 hn H),
    (sound199 hn H),
    (sound200 hn H),
    (sound201 hn H),
    (sound202 hn H),
    (sound203 hn H),
    (sound204 hn H),
    (sound205 hn H),
    (sound206 hn H),
    (sound207 hn H),
    (sound208 hn H),
    (sound209 hn H),
    (sound210 hn H),
    (sound211 hn H),
    (sound212 hn H),
    (sound213 hn H),
    (sound214 hn H),
    (sound215 hn H),
    (sound216 hn H),
    (sound217 hn H),
    (sound218 hn H),
    (sound219 hn H),
    (sound220 hn H),
    (sound221 hn H),
    (sound222 hn H),
    (sound223 hn H),
    (sound224 hn H).trans (eval_embed _ _ _).symm,
    (sound225 hn H).trans (eval_embed _ _ _).symm,
    (sound226 hn H),
    (sound227 hn H),
    (sound228 hn H),
    (sound229 hn H),
    (sound230 hn H),
    (sound231 hn H),
    (sound232 hn H),
    (sound233 hn H),
    (sound234 hn H),
    (sound235 hn H),
    (sound236 hn H),
    (sound237 hn H),
    (sound238 hn H),
    (sound239 hn H),
    (sound240 hn H),
    (sound241 hn H),
    (sound242 hn H),
    (sound243 hn H).trans (eval_embed _ _ _).symm,
    (sound244 hn H),
    (sound245 hn H).trans (eval_embed _ _ _).symm,
    (sound246 hn H),
    (sound247 hn H),
    (sound248 hn H),
    (sound249 hn H),
    (sound250 hn H).trans (eval_embed _ _ _).symm,
    (sound251 hn H),
    (sound252 hn H),
    (sound253 hn H),
    (sound254 hn H),
    (sound255 hn H),
    (sound256 hn H),
    (sound257 hn H),
    (sound258 hn H),
    (sound259 hn H),
    (sound260 hn H),
    (sound261 hn H),
    (sound262 hn H),
    (sound263 hn H),
    (sound264 hn H),
    (sound265 hn H).trans (eval_embed _ _ _).symm,
    (sound266 hn H),
    (sound267 hn H),
    (sound268 hn H),
    (sound269 hn H),
    (sound270 hn H),
    (sound271 hn H),
    (sound272 hn H),
    (sound273 hn H),
    (sound274 hn H),
    (sound275 hn H),
    (sound276 hn H),
    (sound277 hn H),
    (sound278 hn H),
    (sound279 hn H),
    (sound280 hn H),
    (sound281 hn H),
    (sound282 hn H),
    (sound283 hn H),
    (sound284 hn H),
    (sound285 hn H),
    (sound286 hn H),
    (sound287 hn H),
    (sound288 hn H),
    (sound289 hn H),
    (sound290 hn H),
    (sound291 hn H),
    (sound292 hn H),
    (sound293 hn H),
    (sound294 hn H),
    (sound295 hn H).trans (eval_embed _ _ _).symm,
    (sound296 hn H).trans (eval_embed _ _ _).symm,
    (sound297 hn H),
    (sound298 hn H),
    (sound299 hn H),
    (sound300 hn H),
    (sound301 hn H),
    (sound302 hn H),
    (sound303 hn H),
    (sound304 hn H),
    (sound305 hn H),
    (sound306 hn H),
    (sound307 hn H),
    (sound308 hn H),
    (sound309 hn H),
    (sound310 hn H),
    (sound311 hn H),
    (sound312 hn H),
    (sound313 hn H),fun _ => True.intro⟩

#print axioms vertices_correct
end A181199.PathExpression.DAG
