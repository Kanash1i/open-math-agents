import OMAStatements.S_oeis_a181199

/-!
# Adjacent-column interlacing for OEIS A181199

The argument that a determinant of step functions detects interlacing follows
the ordered Volterra-kernel proof in minimumnz's research/five-row-tableaux.
We formalize this step over arbitrary finite column heights and linear orders.
-/

namespace A181199.Interlacing

open scoped BigOperators

variable {α : Type*} [LinearOrder α] {r : ℕ}

/-- The unit step kernel evaluated at a pair of columns. -/
def stepMatrix (x y : Fin r → α) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => if x i < y j then 1 else 0

/-- Successive columns alternate in the global order. -/
def Interlaces (x y : Fin r → α) : Prop :=
  ∀ i j, x i < y j ↔ i ≤ j

open Classical in
/-- The determinant of the one-step kernel is precisely the interlacing indicator. -/
theorem det_stepMatrix (x y : Fin r → α) (hx : Monotone x) (hy : Monotone y) :
    (stepMatrix x y).det = if Interlaces x y then (1 : ℤ) else 0 := by
  classical
  by_cases h : Interlaces x y
  · rw [if_pos h, Matrix.det_of_isUpperTriangular]
    · simp [stepMatrix, h _ _]
    · intro i j hji
      change (if x i < y j then (1 : ℤ) else 0) = 0
      rw [if_neg (fun hij => hji.not_ge ((h i j).mp hij))]
  · rw [if_neg h]
    by_contra hdet
    let entries (j : Fin r) : Finset (Fin r) := Finset.univ.filter (fun i => x i < y j)
    have hentries (j i : Fin r) : i ∈ entries j ↔ x i < y j := by simp [entries]
    have hne (j : Fin r) : (entries j).Nonempty := by
      by_contra hempty
      apply hdet
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      exact if_neg (fun hi => hempty ⟨i, (hentries j i).mpr hi⟩)
    let cutoff (j : Fin r) := (entries j).max' (hne j)
    have signature (i j : Fin r) : x i < y j ↔ i ≤ cutoff j := by
      constructor
      · intro hi
        exact Finset.le_max' _ _ ((hentries j i).mpr hi)
      · intro hi
        exact lt_of_le_of_lt (hx hi) ((hentries j _).mp (Finset.max'_mem _ _))
    have mono : Monotone cutoff := by
      intro i j hij
      exact (signature _ _).mp (lt_of_lt_of_le ((signature _ i).mpr le_rfl) (hy hij))
    have inj : Function.Injective cutoff := by
      intro i j hij
      by_contra hneij
      apply hdet
      apply Matrix.det_zero_of_column_eq hneij
      intro k
      simp only [stepMatrix, signature, hij]
    have hid : cutoff = id := (mono.strictMono_of_injective inj).eq_id
    exact h fun i j => by simpa [hid] using signature i j

/-- The four comparisons in the Left to Solve definition, at arbitrary height. -/
def FourDirections {m n : ℕ} (F : Fin m × Fin n → α) : Prop :=
  ∀ i i' : Fin m, ∀ j j' : Fin n,
    ((i = i' ∧ j'.val = j.val + 1) → F (i, j) < F (i', j')) ∧
    ((i'.val = i.val + 1 ∧ j = j') → F (i, j) < F (i', j')) ∧
    ((i'.val = i.val + 1 ∧ j'.val = j.val + 1) → F (i, j) < F (i', j')) ∧
    ((i'.val = i.val + 1 ∧ j'.val = j.val + 1) → F (i, j') < F (i', j))

/-- The column-interlacing description is equivalent to all four local comparisons.
The separate column condition covers single-column fillings too. -/
theorem fourDirections_iff {m n : ℕ} (F : Fin m × Fin n → α) (hF : Function.Injective F) :
    FourDirections F ↔
      (∀ j, StrictMono (fun i => F (i, j))) ∧
      ∀ j j' : Fin n, j'.val = j.val + 1 →
        Interlaces (fun i => F (i, j)) (fun i => F (i, j')) := by
  constructor
  · intro h
    have col (j : Fin n) : StrictMono (fun i => F (i, j)) := by
      cases m with
      | zero => intro i; exact Fin.elim0 i
      | succ m =>
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        exact (h i.castSucc i.succ j j).2.1 ⟨rfl, rfl⟩
    refine ⟨col, ?_⟩
    intro j j' hj i k
    constructor
    · intro hik
      by_contra! hki
      let s : Fin m := ⟨k.val + 1, by have := i.isLt; change k.val < i.val at hki; omega⟩
      have hks : F (k, j') < F (s, j) := (h k s j j').2.2.2 ⟨rfl, hj⟩
      have hsi : s ≤ i := by change k.val + 1 ≤ i.val; exact hki
      exact (lt_of_le_of_lt ((col j).monotone hsi) hik).not_gt hks
    · intro hik
      exact lt_of_le_of_lt ((col j).monotone hik) ((h k k j j').1 ⟨rfl, hj⟩)
  · rintro ⟨col, cross⟩ i k j j'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, hj⟩
      exact (cross j j' hj i i).mpr le_rfl
    · rintro ⟨hi, rfl⟩
      apply col j
      change i.val < k.val
      omega
    · rintro ⟨hi, hj⟩
      apply (cross j j' hj i k).mpr
      change i.val ≤ k.val
      omega
    · rintro ⟨hi, hj⟩
      have hki : ¬ k ≤ i := by change ¬ k.val ≤ i.val; omega
      have hle := le_of_not_gt (fun h => hki ((cross j j' hj k i).mp h))
      refine lt_of_le_of_ne hle ?_
      intro heq
      have heq' := congrArg (fun p : Fin m × Fin n => p.1.val) (hF heq)
      dsimp at heq'
      omega

/-- A filling of the official problem is valid exactly when every column is
increasing and each adjacent pair has step determinant one. -/
theorem valid_iff_step_determinants {n : ℕ} (M : Fin 5 × Fin n ≃ Fin (5 * n)) :
    OMA.S_oeis_a181199.Valid M ↔
      (∀ j, StrictMono (fun i => M (i, j))) ∧
      ∀ j j' : Fin n, j'.val = j.val + 1 →
        (stepMatrix (fun i => M (i, j)) (fun i => M (i, j'))).det = 1 := by
  change FourDirections M ↔ _
  rw [fourDirections_iff _ M.injective]
  constructor
  · rintro ⟨cols, cross⟩
    refine ⟨cols, fun j k hjk => ?_⟩
    rw [det_stepMatrix _ _ (cols j).monotone (cols k).monotone, if_pos (cross j k hjk)]
  · rintro ⟨cols, det⟩
    refine ⟨cols, fun j k hjk => ?_⟩
    have hd := det j k hjk
    rw [det_stepMatrix _ _ (cols j).monotone (cols k).monotone] at hd
    split at hd
    · assumption
    · contradiction

open Classical in
/-- For width `n+1` this is the contribution of one filling to the counting
integral before normalization. The product has one factor per adjacent pair. -/
noncomputable def weight {m n : ℕ} (F : Fin m × Fin (n+1) → α) : ℤ :=
  if ∀ j, StrictMono (fun i => F (i, j)) then
    ∏ j : Fin n, (stepMatrix (fun i => F (i, j.castSucc)) (fun i => F (i, j.succ))).det
  else 0

open Classical in
theorem weight_eq_indicator {m n : ℕ} (F : Fin m × Fin (n+1) → α)
    (hF : Function.Injective F) :
    weight F = if FourDirections F then (1 : ℤ) else 0 := by
  classical
  by_cases valid : FourDirections F
  · obtain ⟨cols, cross⟩ := (fourDirections_iff _ hF).mp valid
    simp only [weight, if_pos valid, if_pos cols]
    apply Finset.prod_eq_one
    intro j _
    rw [det_stepMatrix _ _ (cols _).monotone (cols _).monotone,
      if_pos (cross j.castSucc j.succ rfl)]
  · rw [if_neg valid]
    by_cases cols : ∀ j, StrictMono (fun i => F (i, j))
    · rw [weight, if_pos cols]
      have broken : ¬ ∀ j : Fin n,
          Interlaces (fun i => F (i, j.castSucc)) (fun i => F (i, j.succ)) := by
        intro h
        apply valid
        apply (fourDirections_iff _ hF).mpr
        refine ⟨cols, ?_⟩
        intro j k hk
        let t : Fin n := ⟨j.val, by have := k.isLt; omega⟩
        have hj : t.castSucc = j := Fin.ext rfl
        have hk' : t.succ = k := Fin.ext hk.symm
        simpa only [hj, hk'] using h t
      obtain ⟨j, hj⟩ := not_forall.mp broken
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [det_stepMatrix _ _ (cols _).monotone (cols _).monotone, if_neg hj]
    · exact if_neg cols

open Classical in
/-- The determinant-product expression gives the literal finite count at any
height, including the three-row count occurring in H2. -/
theorem count_as_sum_weights (m n : ℕ) :
    ((Finset.univ.filter (fun M : Fin m × Fin (n+1) ≃ Fin (m * (n+1)) =>
      FourDirections M)).card : ℤ) =
      ∑ M : Fin m × Fin (n+1) ≃ Fin (m * (n+1)), weight M := by
  classical
  simp_rw [weight_eq_indicator _ (Equiv.injective _)]
  rw [Finset.sum_boole]

/-- The official OEIS sequence now has a kernel-checked determinant-product formula. -/
theorem sequence_as_sum_weights (n : ℕ) :
    (OMA.S_oeis_a181199.a (n+1) : ℤ) =
      ∑ M : Fin 5 × Fin (n+1) ≃ Fin (5 * (n+1)), weight M :=
  count_as_sum_weights 5 n

end A181199.Interlacing
