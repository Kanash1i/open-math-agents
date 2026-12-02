import Realization
import Interpolation

/-! Sharpness over arbitrary real-valued words; signed ternary words form a
smaller class and the optimal sample count there need not be the same. -/
namespace A399743.Periodic
open Finset

/-- On one fixed phase, any prescribed d−1 distinct positive indices can be
exactly the Fibonacci hits of one real-valued periodic word, d=ceil(L/2).
In conjunction with finite_test this proves the sampling threshold is optimal. -/
theorem prescribe_phase_hits {L : ℕ} [NeZero L] (h5 : 5∣L) (r : ℕ) (T : Finset ℕ)
    (ht : T.card+1=(L+1)/2) :
    ∃ w : ZMod L → ℝ, ∀ n : ℕ, 0<n → n ≡ r [MOD 2*L] →
      (weightedRow w n = (Nat.fib n : ℝ) ↔ n∈T) := by
  classical
  let b := fun i : Fin ((L+1)/2) => base L i.val
  obtain ⟨a,nonzero,zeros⟩ := annihilating_coefficients b T (by omega)
  have zeroSet := exact_zero_set b a base_strictAnti.injective base_pos nonzero T ht zeros
  obtain ⟨c,_,formula,_⟩ := difference_spectrum (L:=L) (fun _ => 0) r
  have target (n : ℕ) (hn : 0<n) (hr : n ≡ r [MOD 2*L]) :
      (Nat.fib n:ℝ) = ∑ i, (-c (b i))*b i^n := by
    have H := formula n hn hr
    rw [diffSet_eq_of_dvd h5] at H
    simp only [weightedRow,mul_zero,sum_const_zero,zero_sub] at H
    change -(Nat.fib n:ℝ) = ∑ t∈univ.image b, c t*t^n at H
    rw [Finset.sum_image base_strictAnti.injective.injOn] at H
    simp_rw [neg_mul,Finset.sum_neg_distrib]
    linarith
  obtain ⟨w,hw⟩ := realize_coefficients r (fun i => -c (b i)+a i)
  refine ⟨w,?_⟩
  intro n hn hr
  rw [hw n hr,target n hn hr]
  change (∑ i, (-c (b i)+a i)*b i^n) = (∑ i, -c (b i)*b i^n) ↔ _
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib,add_eq_left,zeroSet]

#print axioms prescribe_phase_hits
end A399743.Periodic
