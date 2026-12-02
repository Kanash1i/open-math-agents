import PolyArithmetic
/-! An exact checker for sums and products of univariate rational polynomials on
the nonnegative half-line. The certificate uses positive-coefficient denominators. -/
namespace A181199.RationalPathCheck
open A181199.Coefficients
structure Fraction where
  num : Poly
  den : Poly

def positive : Poly → Bool
  | [] => false
  | a::as => decide (0<a) && as.all (0 ≤ ·)

private theorem val_nonneg {p : Poly} (h : p.all (0 ≤ ·) = true) {x : ℝ} (hx : 0≤x) :
    0 ≤ val x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

private theorem positive_sound {p : Poly} (h : positive p=true) {x : ℝ} (hx : 0≤x) :
    0 < val x p := by
  cases p with
  | nil => contradiction
  | cons a as =>
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (val_nonneg h.2 hx))

noncomputable def value (x : ℝ) (q : Fraction) := val x q.num / val x q.den
def sumFrac (a b : Fraction) : Fraction :=
  ⟨plus (times a.num b.den) (times a.den b.num), times a.den b.den⟩
def mulFrac (a b : Fraction) : Fraction := ⟨times a.num b.num,times a.den b.den⟩

inductive Expr
| lit (f : Fraction)
| add (l r : Expr)
| mul (l r : Expr)

def collect : Expr → Fraction
  | .lit f => f
  | .add a b => sumFrac (collect a) (collect b)
  | .mul a b => mulFrac (collect a) (collect b)

def good : Expr → Bool
  | .lit f => positive f.den
  | .add a b | .mul a b => good a && good b

noncomputable def interp (x : ℝ) : Expr → ℝ
  | .lit f => value x f
  | .add a b => interp x a + interp x b
  | .mul a b => interp x a * interp x b

private theorem calc_sound (e : Expr) (h : good e=true) {x : ℝ} (hx : 0≤x) :
    interp x e = value x (collect e) ∧ 0 < val x (collect e).den := by
  induction e with
  | lit f => exact ⟨rfl,positive_sound h hx⟩
  | add a b ia ib =>
    have hg : good a=true ∧ good b=true := by simpa only [good,Bool.and_eq_true] using h
    obtain ⟨ha,pa⟩ := ia hg.1
    obtain ⟨hb,pb⟩ := ib hg.2
    simp only [collect,sumFrac,interp,ha,hb,value,val_plus,val_times]
    exact ⟨by field_simp [pa.ne',pb.ne'], mul_pos pa pb⟩
  | mul a b ia ib =>
    have hg : good a=true ∧ good b=true := by simpa only [good,Bool.and_eq_true] using h
    obtain ⟨ha,pa⟩ := ia hg.1
    obtain ⟨hb,pb⟩ := ib hg.2
    simp only [collect,mulFrac,interp,ha,hb,value,val_times]
    exact ⟨by rw [div_mul_div_comm], mul_pos pa pb⟩

def verifies (e : Expr) (target : Fraction) : Bool :=
  good e && positive target.den &&
    zeroCoeffs (plus (times (collect e).num target.den) (scale (-1) (times target.num (collect e).den)))

theorem checked {e : Expr} {target : Fraction} (h : verifies e target=true) {x : ℝ} (hx : 0≤x) :
    interp x e=value x target := by
  simp only [verifies,Bool.and_eq_true] at h
  obtain ⟨he,pe⟩ := calc_sound e h.1.1 hx
  have pt := positive_sound h.1.2 hx
  have hz := val_zero_of_check h.2 x
  rw [he]
  unfold value
  apply (div_eq_div_iff pe.ne' pt.ne').mpr
  simp only [val_plus,val_times,val_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at hz
  linarith
end A181199.RationalPathCheck
