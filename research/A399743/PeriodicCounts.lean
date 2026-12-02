import ExponentialZeros
import PeriodicSpectrum

/-! Counting hits in complete residue classes for a finite positive power sum. -/
namespace A399743.Periodic
open Finset

theorem residue_count (q b : ℕ) (hq : 0<q) (Z : Finset ℕ)
    (h : ∀ r<q, (Z.filter (fun n => n%q=r)).card ≤ b) : Z.card ≤ q*b := by
  calc
    Z.card = ∑ r∈range q, (Z.filter (fun n => n%q=r)).card :=
      Finset.card_eq_sum_card_fiberwise (fun n _ => mem_range.mpr (Nat.mod_lt n hq))
    _ ≤ ∑ _r∈range q, b := Finset.sum_le_sum (fun r hr => h r (Finset.mem_range.mp hr))
    _ = _ := by simp

/-- Any specified finite list of successful indices is too short unless
the representation agrees at every index in this class. -/
theorem agree_class_or_short {S : Finset ℝ} {Q : ℕ → Prop} {f : ℕ → ℝ} {c : ℝ → ℝ}
    (pos : ∀ a∈S,0<a) (formula : ∀ n, Q n → f n = ∑ a∈S,c a*a^n)
    (Z : Finset ℕ) (hz : ∀ n∈Z, Q n ∧ f n=0) :
    (∀ n, Q n → f n=0) ∨ Z.card < S.card := by
  classical
  by_cases h : ∀ a ∈ S, c a = 0
  · left
    intro n hn
    rw [formula n hn]
    exact Finset.sum_eq_zero (fun a ha => by rw [h a ha,zero_mul])
  · right
    push Not at h
    apply Fib743.ExpZeros.card_power_zeros_lt S Z c pos h
    intro n hn
    exact (formula n (hz n hn).1).symm.trans (hz n hn).2

end A399743.Periodic
