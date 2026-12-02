import PeriodicSpectrum

/-! Binet's two positive bases, and their possible collisions with binomial frequencies. -/
namespace A399743.Periodic
open Real
open scoped goldenRatio
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem fibonacci_phase {n r : ℕ} (hn : n ≡ r [MOD 2*L]) :
    (Nat.fib n:ℝ) = (√5)⁻¹ * φ^n - ((-1:ℝ)^r*(√5)⁻¹) * (-ψ)^n := by
  have he : (-1:ℝ)^(2*L)=1 := by rw [(even_two_mul L).neg_pow,one_pow]
  have hnr : (-1:ℝ)^n=(-1:ℝ)^r := pow_eq_pow_of_modEq hn he
  rw [Real.coe_fib_eq, show ψ^n =(-1:ℝ)^r*(-ψ)^n by rw [←hnr,←mul_pow]; simp]
  ring

private theorem angle_mem (i : Fin ((L+1)/2)) : angle L i.val ∈ Set.Icc 0 π := by
  have hL : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hi : (i.val:ℝ)≤L := by exact_mod_cast (show i.val≤L by have := i.isLt; omega)
  refine ⟨by unfold angle; positivity, ?_⟩
  rw [angle,div_le_iff₀ hL]
  exact mul_le_mul_of_nonneg_left hi pi_pos.le

private theorem golden_cos : 2*cos (π/5)=φ := by rw [Real.cos_pi_div_five]; unfold Real.goldenRatio; ring
private theorem conj_cos : 2*cos (2*π/5)= -ψ := by
  rw [show 2*π/5=2*(π/5) by ring,cos_two_mul,Real.cos_pi_div_five]
  unfold Real.goldenConj
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem golden_frequency_iff (i : Fin ((L+1)/2)) : base L i.val=φ ↔ 5*i.val=L := by
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  rw [base,←golden_cos,mul_right_inj' (by norm_num : (2:ℝ)≠0)]
  constructor
  · intro he
    have e := Real.strictAntiOn_cos.injOn (angle_mem i)
      (show π/5 ∈ Set.Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩) he
    unfold angle at e
    field_simp [hL] at e
    have : (5:ℝ)*i.val=L := by linarith only [e]
    exact_mod_cast this
  · intro hi
    congr 1
    unfold angle
    have e : (5:ℝ)*i.val=L := by exact_mod_cast hi
    field_simp [hL]
    rw [←e]
    ring

theorem conjugate_frequency_iff (i : Fin ((L+1)/2)) : base L i.val= -ψ ↔ 5*i.val=2*L := by
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  rw [base,←conj_cos,mul_right_inj' (by norm_num : (2:ℝ)≠0)]
  constructor
  · intro he
    have e := Real.strictAntiOn_cos.injOn (angle_mem i)
      (show 2*π/5 ∈ Set.Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩) he
    unfold angle at e
    field_simp [hL] at e
    have : (5:ℝ)*i.val=2*L := by linarith only [e]
    exact_mod_cast this
  · intro hi
    congr 1
    unfold angle
    have e : (5:ℝ)*i.val=2*L := by exact_mod_cast hi
    field_simp [hL]
    linarith only [e]

theorem excludes_fibonacci_bases (hL : ¬5∣L) (i : Fin ((L+1)/2)) :
    base L i.val ≠ φ ∧ base L i.val ≠ -ψ := by
  rw [ne_eq,golden_frequency_iff,ne_eq,conjugate_frequency_iff]
  omega

#print axioms fibonacci_phase
#print axioms excludes_fibonacci_bases
end A399743.Periodic
