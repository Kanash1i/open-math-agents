import Mathlib

/-! A small exact checker for integer coefficient vectors, in ascending degree. -/
namespace A181199.Coefficients

variable {R : Type*} [CommRing R]

abbrev Poly := List ℤ

def val (x : R) : Poly → R
  | [] => 0
  | c :: cs => (c:R) + x * val x cs

def plus : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | u :: us, v :: vs => (u+v) :: plus us vs

def scale (n : ℤ) (p : Poly) : Poly := p.map (n * ·)

def times : Poly → Poly → Poly
  | [], _ => []
  | a :: as, b => plus (scale a b) (0 :: times as b)

theorem val_plus (x : R) (a b : Poly) : val x (plus a b) = val x a + val x b := by
  induction a generalizing b with
  | nil => simp [val,plus]
  | cons a as ih =>
    cases b with
    | nil => simp [val,plus]
    | cons b bs => simp [val,plus,ih]; ring

theorem val_scale (x : R) (n : ℤ) (p : Poly) : val x (scale n p) = (n:R) * val x p := by
  induction p with
  | nil => simp [scale,val]
  | cons a as ih => simp [val,scale] at ih ⊢; rw [ih]; ring

theorem val_times (x : R) (a b : Poly) : val x (times a b) = val x a * val x b := by
  induction a with
  | nil => simp [times,val]
  | cons c cs ih => rw [times,val_plus,val_scale,val,val,ih]; ring

def zeroCoeffs (p : Poly) : Bool := p.all (· == 0)

theorem val_zero_of_check {p : Poly} (h : zeroCoeffs p = true) (x : R) : val x p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [zeroCoeffs,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [val, h.1, ih h.2]

def vanish4 (p0 p1 p2 p3 v0 v1 v2 v3 : Poly) : Bool :=
  zeroCoeffs (plus (plus (times p0 v0) (times p1 v1)) (plus (times p2 v2) (times p3 v3)))

theorem vanish4_sound {p0 p1 p2 p3 v0 v1 v2 v3 : Poly}
    (h : vanish4 p0 p1 p2 p3 v0 v1 v2 v3 = true) (x : R) :
    val x p0 * val x v0 + val x p1 * val x v1 + val x p2 * val x v2 + val x p3 * val x v3 = 0 := by
  have z := val_zero_of_check h x
  simpa only [val_plus,val_times,add_assoc] using z

structure Row where
  constant : Poly
  three : Poly
  five : Poly

def linearValue (x r s t : R) (v : Row) : R :=
  r * val x v.constant + s * val x v.three + t * val x v.five

def checkRows (p q r s : Poly) (a b c d : Row) : Bool :=
  vanish4 p q r s a.constant b.constant c.constant d.constant &&
  vanish4 p q r s a.three b.three c.three d.three &&
  vanish4 p q r s a.five b.five c.five d.five

theorem checked_rows_sound {p q r s : Poly} {a b c d : Row}
    (h : checkRows p q r s a b c d = true) (x A B C : R) :
    val x p * linearValue x A B C a + val x q * linearValue x A B C b +
    val x r * linearValue x A B C c + val x s * linearValue x A B C d = 0 := by
  simp only [checkRows, Bool.and_eq_true] at h
  unfold linearValue
  linear_combination A * vanish4_sound h.1.1 x + B * vanish4_sound h.1.2 x +
    C * vanish4_sound h.2 x

end A181199.Coefficients
