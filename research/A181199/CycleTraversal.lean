import NetworkCycles
import ScaledRaising
import PathSymmetry

/-! Cycle values in the traversal order used by the symbolic certificate. -/
namespace A181199.Networks

open A181199.Paths A181199.ShortCycles

def cycleTwo (a b : Power) : List (Arrow 2) := cycleNetwork 1 ![a,b]

/-- Consecutive degrees along the cycle, beginning at a sink. -/
def cycleFour (a b c d : Power) : List (Arrow 4) := cycleNetwork 2 ![a,c,b,d]

theorem cycleTwo_value (a b : Power) (n : ℕ) :
    value n (cycleTwo a b) =
      canonicalI 2 (twoPowers (a.val n) (b.val n)) / (2 + a.val n + b.val n : ℕ) := by
  have h := value_two_cycle ![a,b] n
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  apply (eq_div_iff (by positivity : (((2+a.val n+b.val n : ℕ):ℝ)) ≠ 0)).mpr
  simpa [cycleTwo, Nat.add_assoc,mul_comm] using h

/-- The two paths use the displayed traversal and its rotation by two edges.
This is exactly the cyclic rotation convention of the symbolic evaluation. -/
theorem cycleFour_value (a b c d : Power) (n : ℕ) :
    value n (cycleFour a b c d) =
      (canonicalI 4 (fourPowers (a.val n) (b.val n) (c.val n) (d.val n)) +
       canonicalI 4 (fourPowers (c.val n) (d.val n) (a.val n) (b.val n))) /
        (4 + a.val n + b.val n + c.val n + d.val n : ℕ) := by
  have h := value_four_cycle ![a,c,b,d] n
  have rev : canonicalI 4 (fourPowers (b.val n) (a.val n) (d.val n) (c.val n)) =
      canonicalI 4 (fourPowers (c.val n) (d.val n) (a.val n) (b.val n)) := by
    rw [← canonicalI_reverse 4 (fourPowers (c.val n) (d.val n) (a.val n) (b.val n))]
    apply canonicalI_congr
    intro i hi
    interval_cases i <;> rfl
  have sum4 : (4 + ∑ e, ((![a,c,b,d] : Fin 4 → Power) e).val n : ℕ) =
      4+a.val n+b.val n+c.val n+d.val n := by
    rw [Fin.sum_univ_four]
    change 4+(a.val n+c.val n+b.val n+d.val n) = _
    omega
  rw [sum4] at h
  apply (eq_div_iff (by positivity : (((4+a.val n+b.val n+c.val n+d.val n : ℕ):ℝ)) ≠ 0)).mpr
  rw [mul_comm]
  exact h.trans (congrArg (fun x => canonicalI 4 (fourPowers (a.val n) (b.val n) (c.val n) (d.val n)) + x) rev)

end A181199.Networks
