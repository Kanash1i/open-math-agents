import Mathlib

/-! Finite symbolic path calculations for the normalized integrals in the
A181199 certificate of minimumnz. All coefficients act linearly on 1, B₃, B₅. -/
namespace A181199.PathExpression
open Finset

abbrev Shift := List ℤ
def bump (s : Shift) (i : ℕ) : Shift := s.modify i (·+1)
def left (s : Shift) (j : ℕ) := bump (s.take (j+1)) j
def right (s : Shift) (j : ℕ) := bump (s.drop (j+1)) 0

/-- An individual one-edge integral normalized by the factorial at the reference width. -/
noncomputable def single (x : ℝ) (c : ℤ) : ℝ :=
  if 0 ≤ c then 1 / ∏ j ∈ range c.toNat, (x+j+1)
  else ∏ j ∈ range (-c).toNat, (x-j)

noncomputable def weight (x : ℝ) (s : Shift) (i : ℕ) : ℝ :=
  x+(s[i]?.getD 0 : ℤ)+1
noncomputable def total (x : ℝ) (s : Shift) : ℝ := ∑ h ∈ range s.length, weight x s h
noncomputable def factor (x : ℝ) (s : Shift) (i j : ℕ) : ℝ :=
  ((if j < i then 1 else 0) -
    (∑ h ∈ range s.length, if j < h then weight x s h else 0) / total x s) * (-1)^(j+1)

/-- The parent is zero at even lengths, since the two endpoints coincide. -/
noncomputable def rule (x : ℝ) (s : Shift) (i : ℕ) (parent : ℝ)
    (parts : Fin (s.length-1) → ℝ) : ℝ :=
  (-1)^i * (parent / total x s + ∑ j : Fin (s.length-1), factor x s i j * parts j)

structure Row where
  unit : ℝ
  three : ℝ
  five : ℝ

def embed (y : ℝ) : Row := ⟨y,0,0⟩
def baseThree : Row := ⟨0,1,0⟩
def baseFive : Row := ⟨0,0,1⟩
noncomputable def scale (c : ℝ) (r : Row) : Row := ⟨c*r.unit,c*r.three,c*r.five⟩
noncomputable def eval (b c : ℝ) (r : Row) := r.unit+b*r.three+c*r.five
@[simp] theorem eval_embed (b c y : ℝ) : eval b c (embed y)=y := by simp [eval,embed]
@[simp] theorem eval_three (b c : ℝ) : eval b c baseThree=b := by simp [eval,baseThree]
@[simp] theorem eval_five (b c : ℝ) : eval b c baseFive=c := by simp [eval,baseFive]
@[simp] theorem eval_scale (b c x : ℝ) (r : Row) : eval b c (scale x r) = x*eval b c r := by
  unfold scale eval; ring

noncomputable def rowRule (x : ℝ) (s : Shift) (i : ℕ) (parent : Row)
    (parts : Fin (s.length-1) → Row) : Row :=
  ⟨rule x s i parent.unit (fun j => (parts j).unit),
   rule x s i parent.three (fun j => (parts j).three),
   rule x s i parent.five (fun j => (parts j).five)⟩

theorem eval_rule (b c x : ℝ) (s : Shift) (i : ℕ) (p : Row) (parts : Fin (s.length-1) → Row) :
    eval b c (rowRule x s i p parts) = rule x s i (eval b c p) (fun j => eval b c (parts j)) := by
  simp only [eval,rowRule,rule]
  have sums : (∑ j : Fin (s.length-1), factor x s i j * ((parts j).unit+b*(parts j).three+c*(parts j).five)) =
      (∑ j : Fin (s.length-1), factor x s i j*(parts j).unit) +
      b*(∑ j : Fin (s.length-1), factor x s i j*(parts j).three) + c*(∑ j : Fin (s.length-1), factor x s i j*(parts j).five) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    ring
  rw [sums]
  ring

/-- Exactly the one-edge, reversal and raising properties used by the finite certificate.
The shifts and cut indices in the generated proof are checked before each application. -/
structure Laws (n : ℕ) (P : Shift → ℝ) : Prop where
  one (c : ℤ) (valid : 0≤(n:ℤ)+c) : P [c]=single n c
  reverse (s : Shift) (nonempty : s≠[]) (valid : ∀ c∈s, 0≤(n:ℤ)+c) : P s=P s.reverse
  raise (s : Shift) (i : ℕ) (hlen : 2 ≤ s.length) (hi : i < s.length)
    (valid : ∀ c∈s, 0≤(n:ℤ)+c) :
    P (bump s i) = rule n s i (if s.length % 2 = 1 then P s else 0)
      (fun j => P (left s j) * P (right s j))

end A181199.PathExpression
