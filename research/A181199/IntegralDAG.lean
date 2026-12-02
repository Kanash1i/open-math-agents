import PathDAG
import ScaledPathLaws

/-! The finite symbolic table of 314 shifts represents the actual normalized
pinned-path integrals, with both basis elements taken at the same reference width. -/
namespace A181199.PathExpression.DAG
open A181199.Paths

theorem integral_vertices (n : ℕ) (hn : 7≤n) :
    ∀ e ∈ vertices n, scaledShift n e.1 =
      eval (scaledShift n [-4,-4,-4]) (scaledShift n [-2,-2,-2,-2,-2]) e.2 :=
  vertices_correct hn (scaledPathLaws n)

#print axioms integral_vertices
end A181199.PathExpression.DAG
