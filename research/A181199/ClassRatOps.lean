import PathOracle
import PathDAG
import ComponentCoordinates
import CertificateBridge
namespace A181199.ClassRatOps
open A181199.PathOracle A181199.RationalPathCheck A181199.Coefficients A181199.ClassTable
open A181199.Paths A181199.PathExpression.DAG

def addOK (a b c : QRow) : Bool :=
  verifies (.add (.lit a.unit) (.lit b.unit)) c.unit &&
  verifies (.add (.lit a.three) (.lit b.three)) c.three &&
  verifies (.add (.lit a.five) (.lit b.five)) c.five

def scaleOK (f : Fraction) (a c : QRow) : Bool :=
  verifies (.mul (.lit f) (.lit a.unit)) c.unit &&
  verifies (.mul (.lit f) (.lit a.three)) c.three &&
  verifies (.mul (.lit f) (.lit a.five)) c.five

theorem add_sound {a d c : QRow} (h : addOK a d c=true) {x : ℝ} (hx : 0≤x) (b t : ℝ) :
    evaluate x b t a + evaluate x b t d = evaluate x b t c := by
  simp only [addOK,Bool.and_eq_true] at h
  have hu := checked h.1.1 hx
  have hv := checked h.1.2 hx
  have hw := checked h.2 hx
  simp only [interp] at hu hv hw
  unfold evaluate
  linear_combination hu + b*hv+t*hw

theorem scale_sound {f : Fraction} {a c : QRow} (h : scaleOK f a c=true) {x : ℝ} (hx : 0≤x)
    (b t : ℝ) : value x f * evaluate x b t a = evaluate x b t c := by
  simp only [scaleOK,Bool.and_eq_true] at h
  have hu := checked h.1.1 hx
  have hv := checked h.1.2 hx
  have hw := checked h.2 hx
  simp only [interp] at hu hv hw
  unfold evaluate
  linear_combination hu+b*hv+t*hw

theorem pure {r : QRow} (hz : r.three.num=[] ∧ r.five.num=[]) (x b t : ℝ) :
    evaluate x b t r = value x r.unit := by
  simp [evaluate,value,hz.1,hz.2,val]

def fixed (z : ℤ) : Fraction := ⟨[z],[1]⟩
theorem fixed_value (x : ℝ) (z : ℤ) : value x (fixed z) = z := by simp [value,fixed,val]

/-- The table of actual path values agrees with the rational-coordinate table. -/
def Matches (n : ℕ) (x b t : ℝ) : Prop :=
  ∀ e ∈ vertices n, scaledShift n e.1 = evaluate x b t (oracle e.1)

/-- The factorial ratio converting the reference-width normalization into a shifted-width count. -/
noncomputable def widthRatio (k n j : ℕ) : ℝ :=
  ∏ h ∈ Finset.range (k*j), (((k*n : ℕ):ℝ)+h+1)

theorem widthRatio_factorial (k n j : ℕ) :
    widthRatio k n j * (k*n).factorial = ((k*n+k*j).factorial:ℝ) := by
  have help (a b : ℕ) :
      (∏ h ∈ Finset.range b, ((a:ℝ)+h+1)) * (a.factorial:ℝ) = ((a+b).factorial:ℝ) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.prod_range_succ,Nat.add_succ,Nat.factorial_succ, Nat.cast_mul,←ih]
      push_cast
      ring
  exact help _ _

end A181199.ClassRatOps
