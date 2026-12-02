import PeriodicSpectrum

/-! Real periodic weights which realize arbitrary spectral coordinates on one row phase. -/
namespace A399743.Periodic
open Finset Complex
variable {L : ℕ} [NeZero L]

noncomputable def cosineMode (r j : ℕ) (k : ZMod L) : ℝ :=
  (((halfPhase L j)^r)⁻¹ * ZMod.stdAddChar ((j:ZMod L)*k)).re

theorem cosineMode_formula (r j : ℕ) (k : ZMod L) :
    cosineMode r j k = Real.cos ((2*(k.val:ℝ)-r)*angle L j) := by
  have e : (j:ZMod L)*k=(((j*k.val:ℕ):ℤ):ZMod L) := by simp
  rw [cosineMode,halfPhase,e,ZMod.stdAddChar_coe,←Complex.exp_nat_mul,←Complex.exp_neg,
    ←Complex.exp_add,←Complex.exp_ofReal_mul_I_re]
  congr 2
  simp only [angle,ofReal_sub,ofReal_mul,ofReal_div,ofReal_ofNat,ofReal_natCast,
    Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  ring

theorem weightedRow_cosineMode (r : ℕ) (j : Fin ((L+1)/2)) (n : ℕ)
    (h : n ≡ r [MOD 2*L]) : weightedRow (cosineMode (L:=L) r j.val) n = (base L j.val)^n := by
  let z := ZMod.stdAddChar (j.val:ZMod L)
  let a := ((halfPhase L j.val)^r)⁻¹
  have expand : (∑ k ∈ range (n+1), (n.choose k:ℂ) * (a*ZMod.stdAddChar ((j.val:ZMod L)*(k:ZMod L))))
      = a*(1+z)^n := by
    rw [add_comm (1:ℂ),add_pow,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [show ((j.val:ZMod L)*(k:ZMod L)) = k • (j.val:ZMod L) by rw [nsmul_eq_mul,mul_comm],
      AddChar.map_nsmul_eq_pow]
    simp only [one_pow,mul_one]
    dsimp only [z]
    ring
  have hj : j.val < L := by have := j.isLt; have := NeZero.ne L; omega
  have fac := base_factor (j.val:ZMod L)
  rw [ZMod.val_natCast_of_lt hj] at fac
  change 1+z=_ at fac
  rw [fac,mul_pow,pow_eq_pow_of_modEq h (halfPhase_order j.val)] at expand
  have nz : halfPhase L j.val^r ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have cancel : a*((base L j.val:ℂ)^n*halfPhase L j.val^r) = ((base L j.val ^ n:ℝ):ℂ) := by
    unfold a
    push_cast
    field_simp
  rw [cancel] at expand
  have e := congrArg Complex.re expand
  simpa only [weightedRow,cosineMode,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.ofReal_re] using e

noncomputable def realizationWeight (r : ℕ) (A : Fin ((L+1)/2) → ℝ) (k : ZMod L) : ℝ :=
  ∑ j, A j * cosineMode r j.val k

theorem weightedRow_realization (r : ℕ) (A : Fin ((L+1)/2) → ℝ) (n : ℕ)
    (h : n ≡ r [MOD 2*L]) :
    weightedRow (realizationWeight r A) n = ∑ i, A i*(base L i.val)^n := by
  simp only [weightedRow,realizationWeight,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← weightedRow_cosineMode r i n h,weightedRow,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem realize_coefficients (r : ℕ) (A : Fin ((L+1)/2) → ℝ) :
    ∃ w : ZMod L → ℝ, ∀ n : ℕ, n ≡ r [MOD 2*L] →
      weightedRow w n = ∑ i, A i*(base L i.val)^n :=
  ⟨realizationWeight r A, weightedRow_realization r A⟩

#print axioms cosineMode_formula
#print axioms realize_coefficients
end A399743.Periodic
