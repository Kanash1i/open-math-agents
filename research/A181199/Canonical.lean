import BoundaryProduct

namespace A181199.Paths
open Finset MeasureTheory

/-- Pinned path of length l, initially increasing; its final endpoint is one
for odd l and zero for even l. The empty path has weight one. -/
noncomputable def canonicalI (l : ℕ) (p : ℕ → ℕ) : ℝ :=
  if l = 0 then 1 else pathIntegral (l-1) p (cap (l-1))

noncomputable def scaledI (n l : ℕ) (p : ℕ → ℕ) : ℝ :=
  (n.factorial : ℝ)^l * canonicalI l p

def leftP (p : ℕ → ℕ) (j k : ℕ) : ℕ := if k = j then p k+1 else p k

def rightP (p : ℕ → ℕ) (j k : ℕ) : ℕ := if k = 0 then p (j+1+k)+1 else p (j+1+k)

def reversedP (l : ℕ) (p : ℕ → ℕ) (k : ℕ) := p (l-1-k)

@[simp] theorem canonicalI_succ (r : ℕ) (p : ℕ → ℕ) :
    canonicalI (r+1) p = pathIntegral r p (cap r) := by simp [canonicalI]

theorem canonicalI_one (p : ℕ → ℕ) : canonicalI 1 p = 1 / (p 0).factorial := by
  rw [show (1:ℕ) = 0+1 by rfl,canonicalI_succ]
  simp [pathIntegral,pathWeight,edge,vertex,cap,A181199.Volterra.kernel]

theorem scaledI_one (n : ℕ) (p : ℕ → ℕ) :
    scaledI n 1 p = (n.factorial:ℝ) / (p 0).factorial := by
  rw [scaledI,canonicalI_one,pow_one]; ring

#print axioms scaledI_one
end A181199.Paths
