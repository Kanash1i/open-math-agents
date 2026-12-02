import Mathlib

/-! The binomial transform of a periodic real weight has a finite Fourier expansion. -/
namespace A399743.Periodic
open Finset Complex
variable {L : ℕ} [NeZero L]
noncomputable def weightedRow (w : ZMod L → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ)*w k

/-- Fourier inversion followed by the binomial theorem. -/
theorem complex_spectrum (w : ZMod L → ℝ) :
    ∃ C : ZMod L → ℂ, ∀ n, (weightedRow w n : ℂ) =
      ∑ j, C j * (1 + ZMod.stdAddChar j)^n := by
  classical
  let f : ZMod L → ℂ := fun k => (w k : ℂ)
  let C := fun j : ZMod L => (L:ℂ)⁻¹ * ZMod.dft f j
  have inv (k : ℕ) : f k = ∑ j, C j * (ZMod.stdAddChar j)^k := by
    have H := congrFun (ZMod.dft.symm_apply_apply f) (k : ZMod L)
    rw [ZMod.invDFT_apply] at H
    rw [← H,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show j * (k:ZMod L) = k • j by rw [nsmul_eq_mul,mul_comm],AddChar.map_nsmul_eq_pow,smul_eq_mul]
    dsimp [C]
    ring
  refine ⟨C,fun n => ?_⟩
  change ((∑ k ∈ range (n+1), (n.choose k : ℝ)*w k : ℝ):ℂ) = _
  push_cast
  change ∑ k ∈ range (n+1), (n.choose k:ℂ)*f k = _
  simp only [inv,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [add_comm (1:ℂ),add_pow,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [one_pow,mul_one]
  ring

noncomputable def angle (L j : ℕ) : ℝ := Real.pi*j/L
noncomputable def base (L j : ℕ) : ℝ := 2*Real.cos (angle L j)
noncomputable def halfPhase (L j : ℕ) : ℂ := Complex.exp ((angle L j : ℂ)*Complex.I)

theorem base_factor (j : ZMod L) :
    1 + ZMod.stdAddChar j = (base L j.val : ℂ)*halfPhase L j.val := by
  have eta : ZMod.stdAddChar j = Complex.exp (2*(angle L j.val:ℂ)*Complex.I) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j]
    rw [show ((j.val:ZMod L)) = ((j.val:ℤ):ZMod L) by simp,
      ZMod.stdAddChar_coe]
    congr 1
    simp only [angle,ofReal_div,ofReal_mul,ofReal_natCast,Int.cast_natCast]
    ring
  rw [eta]
  simp only [base,halfPhase,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.two_cos]
  rw [add_mul,←Complex.exp_add,←Complex.exp_add]
  ring_nf
  simp [add_comm]

theorem halfPhase_order (j : ℕ) : halfPhase L j ^ (2*L) = 1 := by
  rw [halfPhase,←Complex.exp_nat_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I j using 2
  simp only [angle,ofReal_div,ofReal_mul,ofReal_natCast,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [show (L:ℂ) ≠ 0 by exact_mod_cast NeZero.ne L]

def foldedIndex (L j : ℕ) := min j (L-j)
noncomputable def phase (L j : ℕ) : ℂ :=
  if 2*j ≤ L then halfPhase L j else -halfPhase L j

private theorem phase_order (j : ℕ) : phase L j ^ (2*L) = 1 := by
  unfold phase
  split_ifs
  · exact halfPhase_order _
  · rw [(even_two_mul L).neg_pow,halfPhase_order]

private theorem folded_factor (j : ZMod L) :
    1+ZMod.stdAddChar j=(base L (foldedIndex L j.val):ℂ)*phase L j.val := by
  rw [base_factor,phase]
  split_ifs with h
  · rw [foldedIndex,min_eq_left (by omega)]
  · rw [foldedIndex,min_eq_right (by omega)]
    have hl : L ≠ 0 := NeZero.ne L
    have hj := j.val_lt
    have ang : angle L (L-j.val) = Real.pi-angle L j.val := by
      unfold angle
      rw [Nat.cast_sub (by omega)]
      field_simp
    simp only [base,ang,Real.cos_pi_sub]
    push_cast
    ring



theorem base_pos (i : Fin ((L+1)/2)) : 0 < base L i.val := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hi : (2:ℝ)*i.val < L := by exact_mod_cast (show 2*i.val<L by have := i.isLt; omega)
  have ha : 0≤angle L i.val := by unfold angle; positivity
  have hb : angle L i.val<Real.pi/2 := by
    rw [angle,div_lt_iff₀ hL]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hi)]
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) ha,hb⟩)

theorem base_strictAnti : StrictAnti (fun i : Fin ((L+1)/2) => base L i.val) := by
  intro i j h
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hj : (j.val:ℝ) ≤ L := by exact_mod_cast (show j.val≤L by have := j.isLt; omega)
  have hij : (i.val:ℝ) < j.val := by exact_mod_cast h
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ)<2)
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · unfold angle; positivity
  · rw [angle,div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left hj Real.pi_pos.le
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij Real.pi_pos) hL

/-- On a fixed row residue, the half-angle phases are constant. The omitted
Nyquist frequency has base zero, so it vanishes on every positive row. -/
theorem periodic_spectrum (w : ZMod L → ℝ) (r : ℕ) :
    ∃ A : Fin ((L+1)/2) → ℝ, ∀ (n : ℕ), 0<n → n ≡ r [MOD 2*L] →
      weightedRow w n = ∑ i, A i * (base L i.val)^n := by
  classical
  obtain ⟨C,hc⟩ := complex_spectrum w
  let K (j : ZMod L) := foldedIndex L j.val
  let B (j : ZMod L) := (C j * phase L j.val ^ r).re
  refine ⟨fun i => ∑ j, if K j=i.val then B j else 0, ?_⟩
  intro n hn hm
  have hc' : (weightedRow w n : ℂ) =
      ∑ j, (C j*phase L j.val^r) * ((base L (K j)^n:ℝ):ℂ) := by
    rw [hc]
    apply sum_congr rfl
    intro j _
    rw [folded_factor,mul_pow,pow_eq_pow_of_modEq hm (phase_order j.val),ofReal_pow]
    dsimp [K]
    ring
  have hreal := congrArg Complex.re hc'
  simp only [ofReal_re,Complex.re_sum,Complex.mul_re,ofReal_im,mul_zero,sub_zero] at hreal
  change weightedRow w n = ∑ j, B j * base L (K j)^n at hreal
  rw [hreal]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hz : K j < (L+1)/2
  · let i : Fin ((L+1)/2) := ⟨K j,hz⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro v _ hv
      have ne : K j≠v.val := fun e => hv (Fin.ext e.symm)
      simp [ne]
    · simp
  · have hj := j.val_lt
    have hdouble : 2*(K j)=L := by dsimp [K,foldedIndex] at hz ⊢; omega
    have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
    have hdouble' : 2*(K j:ℝ)=L := by exact_mod_cast hdouble
    have ha : angle L (K j)=Real.pi/2 := by
      rw [angle,div_eq_iff hL]
      rw [←hdouble']
      ring
    rw [show base L (K j)=0 by simp [base,ha],zero_pow hn.ne',mul_zero]
    apply Eq.symm
    apply sum_eq_zero
    intro i _
    have ne : K j≠i.val := by have := i.isLt; omega
    simp [ne]

#print axioms periodic_spectrum
end A399743.Periodic
