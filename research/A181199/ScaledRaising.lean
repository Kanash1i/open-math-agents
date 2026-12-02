import SegmentNormalization

namespace A181199.Paths
open Finset MeasureTheory

theorem cap_in_unit (r : ℕ) : cap r ∈ Set.Icc (0:ℝ) 1 := by
  unfold cap; split <;> simp

/-- A path only reads the exponent assigned to its own edges. -/
theorem canonicalI_congr {l : ℕ} {p q : ℕ → ℕ} (hp : ∀ i < l, p i = q i) :
    canonicalI l p = canonicalI l q := by
  cases l with
  | zero => simp [canonicalI]
  | succ r =>
    simp only [canonicalI_succ,pathIntegral]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    apply prod_congr rfl
    intro i hi
    rw [hp i (mem_range.mp hi)]

theorem scaledI_congr (n : ℕ) {l : ℕ} {p q : ℕ → ℕ} (hp : ∀ i < l, p i = q i) :
    scaledI n l p = scaledI n l q := by
  unfold scaledI; rw [canonicalI_congr hp]

private theorem cut_value {r j : ℕ} (hj : j < r) (p : ℕ → ℕ) :
    boundaryIntegral r p (cap r) j =
      canonicalI (j+1) (leftP p j) * canonicalI (r-j) (rightP p j) := by
  cases r with
  | zero => omega
  | succ n =>
    simpa only [show n+1-j=n-j+1 by omega] using boundary_canonical (⟨j,hj⟩ : Fin (n+1)) p

def edgeMass (p : ℕ → ℕ) (h : ℕ) : ℝ := (p h : ℝ)+1
def totalMass (l : ℕ) (p : ℕ → ℕ) : ℝ := ∑ h ∈ range l, edgeMass p h
noncomputable def cutFactor (l i j : ℕ) (p : ℕ → ℕ) : ℝ :=
  ((if j < i then 1 else 0) -
    (∑ h ∈ range l, if j < h then edgeMass p h else 0) / totalMass l p) * (-1)^(j+1)

theorem canonicalI_raise {l i : ℕ} (hi : i < l) (p : ℕ → ℕ) :
    canonicalI l (Function.update p i (p i+1)) =
    (-1:ℝ)^i * ((if l%2=1 then canonicalI l p else 0)/totalMass l p +
      ∑ j ∈ range (l-1), cutFactor l i j p *
        (canonicalI (j+1) (leftP p j) * canonicalI (l-(j+1)) (rightP p j))) := by
  cases l with
  | zero => omega
  | succ r =>
    have hp := path_integral_raising r p (cap_in_unit r) hi
    let c (j : ℕ) : ℝ := (if j < i then 1 else 0) -
      (∑ h ∈ range (r+1), if j < h then edgeMass p h else 0) / totalMass (r+1) p
    have hs : (∑ j ∈ range r, c j * ((-1:ℝ)^j*boundaryIntegral r p (cap r) j)) =
      -(∑ j ∈ range r, cutFactor (r+1) i j p *
        (canonicalI (j+1) (leftP p j)*canonicalI (r-j) (rightP p j))) := by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      rw [cut_value (mem_range.mp hj),cutFactor,pow_succ]
      dsimp only [c]
      ring
    change pathIntegral r (Function.update p i (p i+1)) (cap r) =
      (-1:ℝ)^i * ((cap r/totalMass (r+1) p)*pathIntegral r p (cap r) -
        ∑ j ∈ range r, c j * ((-1:ℝ)^j*boundaryIntegral r p (cap r) j)) at hp
    rw [hs,sub_neg_eq_add,←canonicalI_succ,←canonicalI_succ] at hp
    simp only [Nat.add_sub_cancel,Nat.add_sub_add_right]
    rw [hp]
    have h0 : Even r ↔ (r+1)%2=1 := by rw [Nat.even_iff]; omega
    by_cases e : Even r
    · simp [cap,e,h0.mp e,div_eq_mul_inv,mul_comm]
    · simp [cap,e,mt h0.mpr e]

/-- The factorial-normalized recurrence used by the symbolic path certificate.
Exponents are arbitrary nonnegative integers and both shorter paths use the
same reference factorial n!. -/
theorem scaledI_raise (n : ℕ) {l i : ℕ} (hi : i < l) (p : ℕ → ℕ) :
    scaledI n l (Function.update p i (p i+1)) =
    (-1:ℝ)^i * ((if l%2=1 then scaledI n l p else 0)/totalMass l p +
      ∑ j ∈ range (l-1), cutFactor l i j p *
        (scaledI n (j+1) (leftP p j) * scaledI n (l-(j+1)) (rightP p j))) := by
  let F : ℝ := (n.factorial:ℝ)^l
  have prod (j : ℕ) (hj : j < l-1) :
      F * (canonicalI (j+1) (leftP p j) * canonicalI (l-(j+1)) (rightP p j)) =
        scaledI n (j+1) (leftP p j) * scaledI n (l-(j+1)) (rightP p j) := by
    have fac : F = (n.factorial:ℝ)^(j+1) * (n.factorial:ℝ)^(l-(j+1)) := by
      rw [←pow_add,show j+1+(l-(j+1))=l by omega]
    rw [fac]
    unfold scaledI
    ring
  have sum : F*(∑ j ∈ range (l-1),cutFactor l i j p *
      (canonicalI (j+1) (leftP p j) * canonicalI (l-(j+1)) (rightP p j))) =
      ∑ j ∈ range (l-1), cutFactor l i j p *
        (scaledI n (j+1) (leftP p j) * scaledI n (l-(j+1)) (rightP p j)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [←prod j (mem_range.mp hj)]
    ring
  have par : F*(if l%2=1 then canonicalI l p else 0) = if l%2=1 then scaledI n l p else 0 := by
    split <;> simp [scaledI,F]
  change F*(canonicalI l _) = _
  rw [canonicalI_raise hi,←sum,←par]
  ring

#print axioms canonicalI_raise
#print axioms scaledI_raise
end A181199.Paths
