import Classification
import CycleTraversal

/-! Standard components of the matching expansion, in the traversal order of the certificate. -/
namespace A181199.ClassTable
open A181199.Networks

inductive Shape
  | path (offsets : List ℕ)
  | cycleTwo (a b : ℕ)
  | cycleFour (a b c d : ℕ)
  deriving DecidableEq, Repr

def affine (s : ℕ) : Power := ⟨1,s⟩

def standard : Shape → Piece
  | .path os => ⟨os.length-1, pinnedPath (os.length-1) (fun i => affine (os[i]?.getD 0))⟩
  | .cycleTwo a b => ⟨2, cycleTwo (affine a) (affine b)⟩
  | .cycleFour a b c d => ⟨4, cycleFour (affine a) (affine b) (affine c) (affine d)⟩

noncomputable def shapeValue (d : ℕ) (s : Shape) := value d (standard s).graph

noncomputable def classValue (d : ℕ) (cs : List Shape) := (cs.map (shapeValue d)).prod

def coeffTable : List (ℤ × List Shape) := [
  (80, [.cycleFour 0 1 1 2,.path [2]]),
  (-160, [.cycleFour 0 1 2 1,.path [2]]),
  (80, [.cycleFour 0 2 1 1,.path [2]]),
  (240, [.cycleTwo 1 1,.cycleTwo 1 1,.path [2]]),
  (-640, [.cycleTwo 1 1,.path [1,1,2]]),
  (-160, [.cycleTwo 1 1,.path [1,2],.path [2]]),
  (160, [.cycleTwo 1 1,.path [1,2,1]]),
  (40, [.cycleTwo 1 1,.path [2],.path [2],.path [2]]),
  (160, [.cycleTwo 1 1,.path [2,0,2]]),
  (-160, [.cycleFour 1 1 1 1,.path [2]]),
  (512, [.path [1,1,1,1,2]]),
  (16, [.path [1,1,1,2],.path [2]]),
  (-288, [.path [1,1,1,2,1]]),
  (192, [.path [1,1,2],.path [1,2]]),
  (-64, [.path [1,1,2],.path [2],.path [2]]),
  (-128, [.path [1,1,2,0,2]]),
  (16, [.path [1,1,2,1],.path [2]]),
  (176, [.path [1,1,2,1,1]]),
  (32, [.path [1,2],.path [1,2],.path [2]]),
  (-64, [.path [1,2],.path [1,2,1]]),
  (-8, [.path [1,2],.path [2],.path [2],.path [2]]),
  (-64, [.path [1,2],.path [2,0,2]]),
  (-128, [.path [1,2,0,1,2]]),
  (16, [.path [1,2,0,2],.path [2]]),
  (16, [.path [1,2,0,2,1]]),
  (8, [.path [1,2,1],.path [2],.path [2]]),
  (192, [.path [1,2,1,0,2]]),
  (1, [.path [2],.path [2],.path [2],.path [2],.path [2]]),
  (8, [.path [2],.path [2],.path [2,0,2]]),
  (16, [.path [2],.path [2,0,1,2]]),
  (-288, [.path [2,0,1,1,2]]),
  (16, [.path [2,0,2,0,2]]),
  (176, [.path [2,1,0,1,2]])]

def threeCoeffTable : List (ℤ × List Shape) := [
  (12, [.cycleTwo 1 1,.path [2]]),
  (-16, [.path [1,1,2]]),
  (-4, [.path [1,2],.path [2]]),
  (4, [.path [1,2,1]]),
  (1, [.path [2],.path [2],.path [2]]),
  (4, [.path [2,0,2]])]

end A181199.ClassTable
