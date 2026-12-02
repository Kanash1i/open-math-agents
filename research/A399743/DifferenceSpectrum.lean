import FibonacciSpectrum

/-! Group equal positive frequencies in the binomial transform minus Binet's formula. -/
namespace A399743.Periodic
open Finset Real
open scoped goldenRatio

noncomputable def freqSet (L : ℕ) : Finset ℝ := by
  classical
  exact univ.image (fun i : Fin ((L+1)/2) => base L i.val)
noncomputable def diffSet (L : ℕ) : Finset ℝ := by
  classical
  exact insert φ (insert (-ψ) (freqSet L))

variable {L : ℕ} [NeZero L]

theorem freqSet_card (L : ℕ) [NeZero L] : (freqSet L).card = (L+1)/2 := by
  classical
  rw [freqSet,card_image_of_injective _ (base_strictAnti.injective)]
  simp

theorem diffSet_card_le (L : ℕ) [NeZero L] : (diffSet L).card ≤ (L+1)/2 + 2 := by
  classical
  unfold diffSet
  have x := Finset.card_insert_le (-ψ) (freqSet L)
  have y := Finset.card_insert_le φ (insert (-ψ) (freqSet L))
  rw [freqSet_card] at x
  omega

omit [NeZero L] in
private theorem mem_freq (i : Fin ((L+1)/2)) : base L i.val ∈ freqSet L := by
  classical
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem diffSet_eq_of_dvd (h5 : 5∣L) : diffSet L = freqSet L := by
  classical
  obtain ⟨k,hk⟩ := h5
  have hp := Nat.pos_of_ne_zero (NeZero.ne L)
  let i : Fin ((L+1)/2) := ⟨k,by omega⟩
  let j : Fin ((L+1)/2) := ⟨2*k,by omega⟩
  have ei := (golden_frequency_iff i).mpr (by change 5*k=L; omega)
  have ej := (conjugate_frequency_iff j).mpr (by change 5*(2*k)=2*L; omega)
  have hi := mem_freq i
  have hj := mem_freq j
  rw [ei] at hi
  rw [ej] at hj
  simp [diffSet,hj,hi]

/-- The nontrivial golden-ratio coefficient persists for every period
not divisible by five, for an arbitrary real-valued periodic weight. -/
theorem difference_spectrum (w : ZMod L → ℝ) (r : ℕ) :
    ∃ c : ℝ → ℝ, (∀ a ∈ diffSet L, 0<a) ∧
      (∀ n : ℕ, 0<n → n ≡ r [MOD 2*L] → weightedRow w n - (Nat.fib n:ℝ) =
        ∑ a ∈ diffSet L, c a * a^n) ∧
      (¬5∣L → ∃ a ∈ diffSet L, c a≠0) := by
  classical
  obtain ⟨A,hA⟩ := periodic_spectrum w r
  let C (a : ℝ) := ∑ i : Fin ((L+1)/2), if base L i.val = a then A i else 0
  let D (a : ℝ) := C a - (if a=φ then (√5)⁻¹ else 0) + (if a= -ψ then (-1:ℝ)^r*(√5)⁻¹ else 0)
  have hφ : φ ∈ diffSet L := by simp [diffSet]
  have hψ : -ψ ∈ diffSet L := by simp [diffSet]
  refine ⟨D,?_,?_,?_⟩
  · intro a ha
    simp only [diffSet,mem_insert,freqSet,mem_image,mem_univ,true_and] at ha
    rcases ha with e|e|⟨i,e⟩
    · rw [e]; exact goldenRatio_pos
    · rw [e]; exact neg_pos.mpr goldenConj_neg
    · rw [←e]; exact base_pos i
  · intro n hn hm
    have hC : (∑ a ∈ diffSet L, C a * a^n) = ∑ i, A i * base L i.val^n := by
      simp only [C,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (base L i.val)]
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · simp [diffSet,mem_freq i]
    have one (q f : ℝ) (hq : q ∈ diffSet L) :
        (∑ a ∈ diffSet L, (if a=q then f else 0)*a^n) = f*q^n := by
      rw [sum_eq_single q]
      · simp
      · intro z _ hz; simp [hz]
      · simp [hq]
    rw [hA n hn hm,fibonacci_phase hm]
    simp only [D,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,hC,one _ _ hφ,one _ _ hψ]
    ring
  · intro h5
    refine ⟨φ,hφ,?_⟩
    have hc : C φ=0 := by
      apply sum_eq_zero
      intro i _
      simp [(excludes_fibonacci_bases h5 i).1]
    have hne : φ ≠ -ψ := by linarith [goldenRatio_add_goldenConj]
    simp [D,hc,hne]

#print axioms difference_spectrum
end A399743.Periodic
