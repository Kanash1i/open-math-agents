import ClassificationShapes
import RawNetworks
import NetworkReduction

/-! Kernel-checkable certificates for an entire matching table. The supplied data are
only indices, reflection flags and maps of finite sets. The verifier recomputes every reduced graph. -/
namespace A181199.ClassTable
open A181199.Networks A181199.MatchingExpansion Finset

structure Witness (d m : ℕ) where
  index : Fin m
  flips : List Bool
  labels : List (Fin d)
  deriving Repr

def decorate (s : Shape) (b : Bool) : Piece :=
  let c := standard s
  if b then ⟨c.dim,c.graph.map Arrow.reflect⟩ else c

def decorated : List Shape → List Bool → List Piece
  | [],_ => []
  | c::cs,bs => decorate c (bs.headD false) :: decorated cs bs.tail

theorem decorated_value (d : ℕ) (cs : List Shape) (bs : List Bool) :
    ((decorated cs bs).map (fun c => value d c.graph)).prod = classValue d cs := by
  have atShape (s : Shape) (b : Bool) : value d (decorate s b).graph = shapeValue d s := by
    cases b <;> simp [decorate,shapeValue,value_reflect]
  induction cs generalizing bs with
  | nil => simp [classValue,decorated]
  | cons c cs ih =>
    simp only [decorated,List.map_cons,List.prod_cons,atShape,ih]
    rfl

def actualParts {d m : ℕ} (tab : Fin m → List Shape) (w : Witness d m) :=
  decorated (tab w.index) w.flips

def embedding {d m : ℕ} [NeZero d] (tab : Fin m → List Shape) (w : Witness d m)
    (i : Fin (pack (actualParts tab w)).dim) : Fin d := w.labels[i.val]?.getD 0

def schedule {k : ℕ} (s t : Term k) : List (Fin (k+k)) :=
  s.edges.map (fun z => Fin.natAdd k z.2) ++ t.edges.map (fun z => Fin.castAdd k z.1) ++ List.finRange (k+k)

def Valid {k m : ℕ} [NeZero (k+k)] (tab : Fin m → List Shape) (s t : Term k) (w : Witness (k+k) m) : Prop :=
  Function.Injective (embedding tab w) ∧
    (reduceAlong (schedule s t) (raw s t)).Perm ((pack (actualParts tab w)).graph.map (Arrow.relabel (embedding tab w)))

instance {k m : ℕ} [NeZero (k+k)] (tab : Fin m → List Shape) (s t : Term k) (w : Witness (k+k) m) :
    Decidable (Valid tab s t w) := inferInstanceAs (Decidable (_ ∧ _))

theorem valid_sound {k m : ℕ} (tab : Fin m → List Shape) (s t : Term (k+1))
    (w : Witness ((k+1)+(k+1)) m) (h : Valid tab s t w) (n : ℕ) :
    value n (raw s t) = classValue n (tab w.index) :=
  (reduceAlong_sound (d:=(k+1)+k) (schedule s t) (raw s t) n).trans <|
    (classify _ _ h.1 _ h.2 n).trans (decorated_value _ _ _)

def coefficient {k m : ℕ} (c : Fin k → ℤ) (cls : Fin k → Fin k → Fin m) (i : Fin m) : ℤ :=
  ∑ t, ∑ s, if cls t s = i then c t * c s else 0

/-- Group a double finite sum into classes using signed integer coefficients. -/
theorem aggregate {k m : ℕ} (c : Fin k → ℤ) (cls : Fin k → Fin k → Fin m) (F : Fin m → ℝ) :
    (∑ t, ∑ s, (c t : ℝ) * c s * F (cls t s)) =
      ∑ i, (coefficient c cls i : ℝ) * F i := by
  have regroup (g : Fin m → Fin k → Fin k → ℝ) :
      (∑ i, ∑ t, ∑ s, g i t s) = ∑ t, ∑ s, ∑ i, g i t s := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_comm]
  symm
  calc
    _ = ∑ i, ∑ t, ∑ s, (if cls t s = i then (c t : ℝ)*c s else 0) * F i := by
      simp [coefficient, Finset.sum_mul,apply_ite (Int.cast : ℤ → ℝ)]
    _ = ∑ t, ∑ s, ∑ i, (if cls t s = i then (c t : ℝ)*c s else 0) * F i := regroup _
    _ = _ := by simp [ite_mul]

/-- Evaluate a finite coefficient table using the list representation consumed by the path certificate. -/
theorem table_sum (rows : List (ℤ × List Shape)) (n : ℕ) :
    (∑ i : Fin rows.length, ((rows[i].1 : ℤ) : ℝ) * classValue n rows[i].2) =
      (rows.map (fun r => (r.1 : ℝ) * classValue n r.2)).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

end A181199.ClassTable
