import Mathlib

/-! Distinct real exponentials with nonzero coefficients form a Chebyshev system.
The finite-size version gives a bound for exceptions in periodic Pascal-row formulas. -/
namespace Fib743.ExpZeros
open Finset Real Set

noncomputable def sumExp {k : ℕ} (a c : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ j, c j * exp (a j * x)

/-- A real exponential sum with k+1 distinct ordered exponents and nonzero
coefficients cannot vanish at k+1 distinct ordered real arguments. -/
theorem no_full_zeros (k : ℕ) (a c z : Fin (k+1) → ℝ) (ha : StrictMono a)
    (hc : ∀ j, c j ≠ 0) (hz : StrictMono z) (h : ∀ j, sumExp a c (z j) = 0) : False := by
  induction k with
  | zero =>
    have hf := h 0
    simp [sumExp,hc 0] at hf
  | succ k ih =>
    let b (j : Fin (k+1)) := a j.succ - a 0
    let d (j : Fin (k+1)) := c j.succ * b j
    let F (x : ℝ) := c 0 + sumExp b (fun j => c j.succ) x
    have trans (x : ℝ) : F x = sumExp a c x * exp (-(a 0*x)) := by
      rw [sumExp,Finset.sum_mul,Fin.sum_univ_succ]
      simp only [F,sumExp,b,mul_assoc,←Real.exp_add]
      simp [sub_eq_add_neg,add_mul]
    have zero (j) : F (z j) = 0 := by rw [trans,h j,zero_mul]
    have der (x : ℝ) : HasDerivAt F (sumExp b d x) x := by
      have term (j : Fin (k+1)) : HasDerivAt (fun y : ℝ => c j.succ * exp (b j*y))
          (d j * exp (b j*x)) x := by
        have inner := (hasDerivAt_id x).const_mul (b j)
        convert (inner.exp.const_mul (c j.succ)) using 1 <;> first | rfl | (dsimp [d]; ring)
      simpa [F,sumExp] using (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => term j)).const_add (c 0)
    have next (j : Fin (k+1)) : ∃ t ∈ Ioo (z j.castSucc) (z j.succ), sumExp b d t = 0 := by
      apply exists_hasDerivAt_eq_zero (f:=F) (hz Fin.castSucc_lt_succ)
      · exact (continuous_iff_continuousAt.mpr fun x => (der x).continuousAt).continuousOn
      · rw [zero,zero]
      · exact fun x _ => der x
    choose y hbetween hy using next
    refine ih b d y (fun i j hh => sub_lt_sub_right (ha (Fin.succ_lt_succ_iff.mpr hh)) _) ?_ ?_ hy
    · intro j
      exact mul_ne_zero (hc _) (sub_ne_zero.mpr (ha (Fin.succ_pos j)).ne')
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      exact lt_trans (hbetween j.castSucc).2 (hbetween j.succ).1

/-- Finite-set version, allowing coefficients equal to zero. -/
theorem card_zeros_lt (S Z : Finset ℝ) (c : ℝ → ℝ) (nontrivial : ∃ a∈S, c a≠0)
    (zeros : ∀ x∈Z, ∑ a∈S, c a * Real.exp (a*x) = 0) : Z.card < S.card := by
  classical
  let T := S.filter (fun a => c a ≠ 0)
  have tpos : 0 < T.card := by
    obtain ⟨a,ha,hc⟩ := nontrivial
    exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hc⟩⟩
  have tsub : T ⊆ S := Finset.filter_subset _ _
  by_contra! bad
  let k := T.card-1
  have hk : T.card=k+1 := by dsimp [k]; omega
  let E := T.orderEmbOfFin hk
  let I : Fin (k+1) → Fin Z.card := fun i => ⟨i.val,lt_of_lt_of_le i.isLt
    (hk ▸ (Finset.card_le_card tsub).trans bad)⟩
  let z : Fin (k+1) → ℝ := fun i => Z.orderEmbOfFin rfl (I i)
  apply no_full_zeros k E (fun j => c (E j)) z E.strictMono
  · exact fun j => (Finset.mem_filter.mp (T.orderEmbOfFin_mem hk j)).2
  · exact (Z.orderEmbOfFin rfl).strictMono.comp (show StrictMono I from fun _ _ h => h)
  · intro j
    rw [sumExp]
    let f := fun y : ℝ => c y * Real.exp (y*z j)
    change (∑ i, f (E i))=0
    calc
      _ = ∑ y : T, f y.val := (T.orderIsoOfFin hk).toEquiv.sum_comp (fun y => f y.val)
      _ = ∑ y∈T, f y := Finset.sum_attach T f
      _ = ∑ y∈S, f y := by
        apply Finset.sum_subset tsub
        intro i hi hnot
        have hz : c i = 0 := by by_contra! h; exact hnot (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp [f,hz]
      _ = 0 := zeros _ (Z.orderEmbOfFin_mem rfl (I j))

/-- A nonzero finite power sum with positive distinct bases has fewer
integer zeros than available bases. Coefficients may individually vanish. -/
theorem card_power_zeros_lt (S : Finset ℝ) (Z : Finset ℕ) (c : ℝ → ℝ)
    (positive : ∀ a∈S, 0<a) (nontrivial : ∃ a∈S, c a ≠ 0)
    (zeros : ∀ n∈Z, ∑ a∈S, c a * a^n = 0) : Z.card < S.card := by
  classical
  have ilog : Set.InjOn Real.log (S : Set ℝ) := by
    intro a ha b hb h
    simpa [Real.exp_log (positive a ha),Real.exp_log (positive b hb)] using congrArg Real.exp h
  have icast : Set.InjOn (fun n : ℕ => (n:ℝ)) (Z : Set ℕ) :=
    fun _ _ _ _ h => Nat.cast_injective h
  have nonz : ∃ t ∈ S.image Real.log, c (Real.exp t) ≠ 0 := by
    obtain ⟨a,ha,hc⟩ := nontrivial
    exact ⟨Real.log a,Finset.mem_image_of_mem _ ha,by simpa [Real.exp_log (positive a ha)] using hc⟩
  have hz : ∀ x ∈ Z.image (fun n : ℕ => (n:ℝ)),
      ∑ t∈S.image Real.log, c (Real.exp t) * Real.exp (t*x)=0 := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.sum_image ilog]
    calc
      _ = ∑ a∈S, c a*a^n := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Real.exp_log (positive a ha),mul_comm (Real.log a),Real.exp_nat_mul,Real.exp_log (positive a ha)]
      _ = 0 := zeros _ hn
  simpa only [Finset.card_image_of_injOn ilog,Finset.card_image_of_injOn icast] using
    card_zeros_lt _ _ _ nonz hz

#print axioms card_power_zeros_lt
#print axioms card_zeros_lt
#print axioms no_full_zeros
end Fib743.ExpZeros
