"""Connect the checked rows for the finite path DAG to the lookup by path shifts."""
import re,ast
from pathlib import Path
root=Path(__file__).resolve().parent
nodes=[(int(i),tuple(ast.literal_eval(k))) for k,i in re.findall(r'^  \| (\[.*?\]) => row_(\d+)',(root/'PathOracle.lean').read_text(),re.M)]
out='''import CheckedNodesFinal

namespace A181199.CertifiedPathOracle
open A181199.PathExpression A181199.PathExpression.DAG A181199.PathOracle A181199.RationalPathCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem transportRow {x n : ℝ} (hx : x+7=n) (b c : ℝ) (f : ℝ → PathExpression.Row)
    (q : QRow) (h : f (x+7)=render x q) :
    eval b c (f n)=evaluate x b c q := by rw [←hx,h]; rfl

private theorem transportScalar {x n : ℝ} (hx : x+7=n) (b c : ℝ) (f : ℝ → ℝ) (q : QRow)
    (h : f (x+7)=value x q.unit) (ht : q.three=qZero) (hf : q.five=qZero) :
    eval b c (embed (f n))=evaluate x b c q := by simp [←hx,h,eval_embed,evaluate,ht,hf,valueZero]

theorem oracle_vertices (n : ℕ) (hn : 7≤n) (b c : ℝ) :
    ∀ e ∈ vertices n, eval b c e.2 = evaluate ((n:ℝ)-7) b c (oracle e.1) := by
  let x : ℝ := (n:ℝ)-7
  have hx : 0≤x := by dsimp [x]; exact sub_nonneg.mpr (by exact_mod_cast hn)
  have eqn : x+7=(n:ℝ) := by dsimp [x]; ring
  unfold vertices
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
'''
# The expected lookup on each path reduces by the defining equations of oracle.
proofs=[f'transportRow eqn b c node{i} row_{i} (flat{i} x hx)' if len(k)>2 else f'transportScalar eqn b c node{i} row_{i} (flat{i} x hx) rfl rfl' for i,k in nodes]
out+='  exact ⟨'+',\n    '.join(proofs)+', fun _ => True.intro⟩\n\n#print axioms oracle_vertices\nend A181199.CertifiedPathOracle\n'
(root/'CertifiedPathOracle.lean').write_text(out)
