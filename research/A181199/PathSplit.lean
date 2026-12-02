import WeightedPath
import Pinning

/-! Integrating out one turning vertex of an arbitrary alternating path. -/
namespace A181199.Paths
open A181199.Volterra Finset MeasureTheory Set

noncomputable def otherEdges (l j : ℕ) (p : ℕ → ℕ) (t : ℕ → ℝ) : ℝ :=
  ∏ h ∈ ((range l).erase j).erase (j+1), edge h (p h) t

noncomputable def cap (j : ℕ) : ℝ := if Even j then 1 else 0

noncomputable def splitWeight (l j : ℕ) (p : ℕ → ℕ) (t : ℕ → ℝ) : ℝ :=
  let y := Function.update t (j+1) (cap j)
  edge j (p j+1) y * edge (j+1) (p (j+1)+1) y * otherEdges l j p t

private theorem other_update (l j : ℕ) (p : ℕ → ℕ) (t : ℕ → ℝ) (z : ℝ) :
    otherEdges l j p (Function.update t (j+1) z) = otherEdges l j p t := by
  apply prod_congr rfl
  intro h hh
  have h0 := (mem_erase.mp hh).1
  have h1 := (mem_erase.mp (mem_erase.mp hh).2).1
  have h2 : h+1 ≠ j+1 := by omega
  simp [edge,Function.update_of_ne h0,Function.update_of_ne h2]

private theorem decompose_raises {l j : ℕ} (hj : j+1 < l) (p : ℕ → ℕ) (t : ℕ → ℝ) :
    raisedWeight l p t j + raisedWeight l p t (j+1) =
     (edge j (p j) t * edge (j+1) (p (j+1)+1) t +
      edge j (p j+1) t * edge (j+1) (p (j+1)) t) * otherEdges l j p t := by
  have hsucc : j+1 ∈ (range l).erase j := mem_erase.mpr ⟨by omega,mem_range.mpr hj⟩
  have hprev : j ∈ (range l).erase (j+1) := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  unfold raisedWeight otherEdges
  rw [← mul_prod_erase _ _ hsucc, ← mul_prod_erase _ _ hprev,
    show ((range l).erase (j+1)).erase j = ((range l).erase j).erase (j+1) by ext h; simp only [mem_erase]; tauto]
  ring

/-- Both incident derivative terms integrate to the boundary product; all the other edges
are retained without a positivity condition on any exponent. -/
theorem slice_turn {l j : ℕ} (hj : j+1 < l) (p : ℕ → ℕ) (t : ℕ → ℝ)
    (hx : t j ∈ Set.Icc 0 1) (hy : t (j+2) ∈ Set.Icc 0 1) :
    (∫ z in (0:ℝ)..1, raisedWeight l p (Function.update t (j+1) z) j +
      raisedWeight l p (Function.update t (j+1) z) (j+1)) = splitWeight l j p t := by
  simp_rw [decompose_raises hj,other_update]
  rw [intervalIntegral.integral_mul_const]
  unfold splitWeight
  congr 1
  have h0 : j ≠ j+1 := by omega
  have h2 : j+2 ≠ j+1 := by omega
  by_cases e : Even j
  · have e' : ¬ Even (j+1) := by rcases e with ⟨k,hk⟩; rintro ⟨k',hk'⟩; omega
    simpa [edge,cap,e,e',Function.update_of_ne h0,Function.update_of_ne h2] using
      (pin_peak (p j) (p (j+1)) hx hy)
  · have e' : Even (j+1) := by
      obtain ⟨z,hz⟩ := Nat.not_even_iff_odd.mp e
      exact ⟨z+1, by omega⟩
    simpa [edge,cap,e,e',Function.update_of_ne h0,Function.update_of_ne h2] using
      (pin_valley (p j) (p (j+1)) hx hy)

#print axioms slice_turn
end A181199.Paths
