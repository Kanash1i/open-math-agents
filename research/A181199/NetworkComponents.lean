import Networks
import ComponentMeasure

/-! Graph isomorphisms, independent components and the pinned path normal form. -/
namespace A181199.Networks
open A181199.Volterra A181199.Paths MeasureTheory

def Node.relabel {a b : ℕ} (f : Fin a → Fin b) : Node a → Node b
  | .low => .low
  | .high => .high
  | .var i => .var (f i)

def Arrow.relabel {a b : ℕ} (f : Fin a → Fin b) (e : Arrow a) : Arrow b :=
  ⟨e.src.relabel f, e.dst.relabel f, e.power⟩

@[simp] theorem Node.eval_relabel {a b : ℕ} (f : Fin a → Fin b) (v : Node a) (x : Fin b → ℝ) :
    (v.relabel f).eval x = v.eval (x ∘ f) := by cases v <;> rfl

@[simp] theorem Arrow.eval_relabel {a b : ℕ} (f : Fin a → Fin b) (e : Arrow a) (n : ℕ) (x : Fin b → ℝ) :
    (e.relabel f).eval n x = e.eval n (x ∘ f) := by simp [Arrow.relabel,Arrow.eval]

theorem weight_relabel {a b : ℕ} (f : Fin a → Fin b) (g : List (Arrow a)) (n : ℕ) (x : Fin b → ℝ) :
    weight n (g.map (Arrow.relabel f)) x = weight n g (x ∘ f) := by
  simp [weight,List.map_map,Function.comp_def]

/-- Relabel the free vertices by a permutation; pinned endpoints stay fixed. -/
theorem value_relabel {a b : ℕ} (f : Fin a ≃ Fin b) (g : List (Arrow a)) (n : ℕ) :
    value n (g.map (Arrow.relabel f)) = value n g := by
  simp only [value,weight_relabel]
  exact A181199.ComponentMeasure.axes f _

def disjointUnion {a b : ℕ} (g : List (Arrow a)) (h : List (Arrow b)) : List (Arrow (a+b)) :=
  g.map (Arrow.relabel (Fin.castAdd b)) ++ h.map (Arrow.relabel (Fin.natAdd a))

theorem weight_append {d : ℕ} (g h : List (Arrow d)) (n : ℕ) (x : Fin d → ℝ) :
    weight n (g++h) x = weight n g x * weight n h x := by simp [weight]

/-- Integration over a disjoint union factors without any side conditions.
Common fixed endpoints are allowed because they contribute no variables. -/
theorem value_disjointUnion {a b : ℕ} (g : List (Arrow a)) (h : List (Arrow b)) (n : ℕ) :
    value n (disjointUnion g h) = value n g * value n h := by
  simp only [value,disjointUnion,weight_append,weight_relabel]
  exact A181199.ComponentMeasure.blocks _ _

def Node.reflect {d : ℕ} : Node d → Node d
  | .low => .high
  | .high => .low
  | .var i => .var i

/-- Complement all coordinates and interchange source and target. -/
def Arrow.reflect {d : ℕ} (e : Arrow d) : Arrow d :=
  ⟨e.dst.reflect, e.src.reflect, e.power⟩

theorem Node.eval_reflect {d : ℕ} (v : Node d) (x : Fin d → ℝ) :
    v.reflect.eval x = 1-v.eval (1-x) := by cases v <;> simp [Node.reflect,Node.eval]

theorem Arrow.eval_reflect {d : ℕ} (e : Arrow d) (n : ℕ) (x : Fin d → ℝ) :
    e.reflect.eval n x = e.eval n (1-x) := by
  simp [Arrow.eval,Arrow.reflect,Node.eval_reflect,A181199.ShortCycles.reflect_kernel]

theorem weight_reflect {d : ℕ} (g : List (Arrow d)) (n : ℕ) (x : Fin d → ℝ) :
    weight n (g.map Arrow.reflect) x = weight n g (1-x) := by
  simp [weight,List.map_map,Function.comp_def,Arrow.eval_reflect]

theorem value_reflect {d : ℕ} (g : List (Arrow d)) (n : ℕ) :
    value n (g.map Arrow.reflect) = value n g := by
  simp only [value,weight_reflect]
  exact A181199.ComponentMeasure.reflect _

/-- There are r free vertices between the two pinned endpoints. -/
def pathNode (r i : ℕ) : Node r :=
  if i=0 then .low else if h : i-1 < r then .var ⟨i-1,h⟩
  else if Even r then .high else .low

def pathArrow (r : ℕ) (p : ℕ → Power) (i : ℕ) : Arrow r :=
  if Even i then ⟨pathNode r i, pathNode r (i+1), p i⟩
  else ⟨pathNode r (i+1), pathNode r i, p i⟩

def pinnedPath (r : ℕ) (p : ℕ → Power) : List (Arrow r) :=
  List.ofFn (fun i : Fin (r+1) => pathArrow r p i.val)

theorem pathNode_eval (r i : ℕ) (x : Fin r → ℝ) :
    (pathNode r i).eval x = vertex (cap r) x i := by
  unfold pathNode vertex cap
  split <;> rename_i h
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem pathArrow_eval (r : ℕ) (p : ℕ → Power) (i n : ℕ) (x : Fin r → ℝ) :
    (pathArrow r p i).eval n x = edge i ((p i).val n) (vertex (cap r) x) := by
  by_cases h : Even i <;> simp [pathArrow,edge,h,Arrow.eval,pathNode_eval]

theorem weight_pinnedPath (r : ℕ) (p : ℕ → Power) (n : ℕ) (x : Fin r → ℝ) :
    weight n (pinnedPath r p) x = pathWeight (r+1) (fun i => (p i).val n) (vertex (cap r) x) := by
  simp only [weight,pinnedPath,List.map_ofFn,List.prod_ofFn,Function.comp_apply,pathArrow_eval,pathWeight]
  exact Fin.prod_univ_eq_prod_range (fun i => edge i ((p i).val n) (vertex (cap r) x)) (r+1)

/-- The graph encoding of a traversal starting upward has exactly the pinned path integral
used by the coefficient certificate, for arbitrary affine degrees and any path length. -/
theorem value_pinnedPath (r : ℕ) (p : ℕ → Power) (n : ℕ) :
    value n (pinnedPath r p) = canonicalI (r+1) (fun i => (p i).val n) := by
  simp only [value,weight_pinnedPath,canonicalI_succ,pathIntegral]

end A181199.Networks
