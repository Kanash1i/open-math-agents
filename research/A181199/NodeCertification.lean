import PathOracle
import PathDAG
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

def qZero : Fraction := ⟨[],[1]⟩
@[simp] theorem valueZero (x : ℝ) : value x qZero = 0 := by simp [value,qZero,Coefficients.val]
noncomputable def render (x : ℝ) (q : QRow) : PathExpression.Row :=
  ⟨value x q.unit,value x q.three,value x q.five⟩
theorem rowEq {a b : PathExpression.Row} (hu : a.unit=b.unit) (ht : a.three=b.three) (hf : a.five=b.five) : a=b := by
  cases a; cases b; simp_all
end A181199.CertifiedPathOracle
