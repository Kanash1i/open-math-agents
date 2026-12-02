import ClassificationShapes
import ScaledPathLaws

/-! The path and cycle expressions used for a reference width and an integer shift. -/
namespace A181199.ClassTable
open A181199.Paths

def shiftOffsets (j : ℕ) (os : List ℕ) : List ℤ :=
  os.map (fun (a : ℕ) => (a:ℤ) + (j:ℤ) - 2)

noncomputable def cycleDivisor (n j : ℕ) (os : List ℕ) : ℝ :=
  (os.length:ℝ) + (os.length:ℝ)*(n:ℝ) + ((shiftOffsets j os).map (fun z => (z:ℝ))).sum

noncomputable def scaledPart (n j : ℕ) : Shape → ℝ
  | .path os => scaledShift n (shiftOffsets j os)
  | .cycleTwo a b => scaledShift n (shiftOffsets j [a,b]) / cycleDivisor n j [a,b]
  | .cycleFour a b c d =>
    (scaledShift n (shiftOffsets j [a,b,c,d]) + scaledShift n (shiftOffsets j [c,d,a,b])) /
      cycleDivisor n j [a,b,c,d]

noncomputable def scaledClass (n j : ℕ) (cs : List Shape) : ℝ := (cs.map (scaledPart n j)).prod

end A181199.ClassTable
