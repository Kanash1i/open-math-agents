import ClassificationTableCore
import ThreeRows

namespace A181199.ClassTable.Three

open A181199.ClassTable

abbrev terms := A181199.ThreeRows.terms

def shapes (i : Fin 6) : List Shape := threeCoeffTable[i.val].2

def weights (i : Fin 6) : ℤ := threeCoeffTable[i.val].1

def row0 : Fin 4 → Witness 6 6 := ![⟨4, [], []⟩,
  ⟨2, [true], [3]⟩,
  ⟨2, [true], [3]⟩,
  ⟨2, [true], [4]⟩]

def row1 : Fin 4 → Witness 6 6 := ![⟨2, [], [1]⟩,
  ⟨0, [], [3,1]⟩,
  ⟨1, [], [1,3]⟩,
  ⟨5, [], [1,4]⟩]

def row2 : Fin 4 → Witness 6 6 := ![⟨2, [], [2]⟩,
  ⟨1, [], [2,3]⟩,
  ⟨0, [], [3,2]⟩,
  ⟨1, [true], [4,2]⟩]

def row3 : Fin 4 → Witness 6 6 := ![⟨2, [], [2]⟩,
  ⟨3, [], [2,3]⟩,
  ⟨1, [true], [3,2]⟩,
  ⟨0, [], [4,2]⟩]

def rows := ![row0,
  row1,
  row2,
  row3]

def idx (t s : Fin 4) : Fin 6 := (rows t s).index

end A181199.ClassTable.Three
