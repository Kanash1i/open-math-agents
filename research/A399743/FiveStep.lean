import PeriodicSpectrum

/-! A common constant-coefficient recurrence for every period-five periodic binomial
transform and the Fibonacci sequence, including the initial row. -/
namespace A399743.Periodic
open Finset Complex

/-- For z^5=1, the cubic (X−1024)(X²−123X+1) vanishes at X=(1+z)^10.
The quotient of the resulting polynomial in z by z^5−1 is written in factored form. -/
private theorem root_identity (z : ℂ) (h : z^5=1) :
    (1+z)^30 = 1147*(1+z)^20 - 125953*(1+z)^10 + 1024 := by
  linear_combination
    ((z+3)*(z^4+2*z^3+4*z^2-2*z+11)*(z^4+6*z^3+16*z^2+26*z+31)*
      (z^2+z-1)*(z^2+3*z+1)*(z^4+2*z^3+4*z^2+3*z+1)*
      (z^4+6*z^3+16*z^2+21*z+11)*(z^4+7*z^3+19*z^2+23*z+11))*h

theorem weightedRow_five_step (w : ZMod 5 → ℝ) (n : ℕ) :
    weightedRow w (n+30) = 1147*weightedRow w (n+20) - 125953*weightedRow w (n+10) + 1024*weightedRow w n := by
  obtain ⟨c,hc⟩ := complex_spectrum w
  have eqn (j : ZMod 5) :
      c j*(1+ZMod.stdAddChar j)^(n+30) = 1147*(c j*(1+ZMod.stdAddChar j)^(n+20)) -
        125953*(c j*(1+ZMod.stdAddChar j)^(n+10)) + 1024*(c j*(1+ZMod.stdAddChar j)^n) := by
    have h : (ZMod.stdAddChar j)^5=1 := by
      rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
      rw [ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
    simp only [pow_add]
    linear_combination c j*(1+ZMod.stdAddChar j)^n * (root_identity (ZMod.stdAddChar j) h)
  apply Complex.ofReal_injective
  push_cast
  simp only [hc,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => eqn j)

private theorem fib_five_step (n : ℕ) : (Nat.fib (n+30):ℝ) = 1147*(Nat.fib (n+20):ℝ) -
    125953*(Nat.fib (n+10):ℝ) + 1024*(Nat.fib n:ℝ) := by
  rw [show n+30=n+29+1 by omega,Nat.fib_add n 29,show n+20=n+19+1 by omega,Nat.fib_add n 19,
    show n+10=n+9+1 by omega,Nat.fib_add n 9]
  norm_num
  ring

noncomputable def fiveError (w : ZMod 5 → ℝ) (n : ℕ) := weightedRow w n - (Nat.fib n:ℝ)

theorem five_step (w : ZMod 5 → ℝ) (n : ℕ) :
    fiveError w (n+30) = 1147*fiveError w (n+20) - 125953*fiveError w (n+10) + 1024*fiveError w n := by
  unfold fiveError
  rw [weightedRow_five_step,fib_five_step]
  ring

#print axioms five_step
end A399743.Periodic
