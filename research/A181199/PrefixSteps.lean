import OMAStatements.S_oeis_a181199

/-! The exact transition rule used in the partial-row-length dynamic program for A181199.
A filling is a permutation, so its cells have a unique order of arrival.
At any width its four geometric inequalities are equivalent to the checks below. -/

namespace FiveRowPrefixes
open OMA.S_oeis_a181199 Finset
abbrev Filling (n : ℕ) := Fin 5 × Fin n ≃ Fin (5*n)

/-- Length of row i just before rank t arrives. -/
def rowLength {n : ℕ} (M : Filling n) (t : ℕ) (i : Fin 5) : ℕ :=
  (univ.filter fun j : Fin n => (M (i,j)).val<t).card

/-- The initial row has no predecessor. At the last column, clip the upper-row
requirement to the width instead of asking for a column outside the board. -/
def allowed (n : ℕ) (v : Fin 5 → ℕ) (i : Fin 5) : Prop :=
  v i < n ∧ ∀ u : Fin 5, i.val = u.val+1 → min n (v i+2) ≤ v u

theorem prefix_mono {n : ℕ} (M : Filling n) {s t : ℕ} (hst : s≤t) (i : Fin 5) :
    rowLength M s i ≤ rowLength M t i := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hst⟩

private theorem below_iff {n : ℕ} (M : Filling n) (i : Fin 5)
    (hm : StrictMono (fun j : Fin n => M (i,j))) (j : Fin n) (t : ℕ) :
    j.val < rowLength M t i ↔ (M (i,j)).val < t := by
  constructor
  · intro hj
    by_contra! h
    have sub : (univ.filter fun k : Fin n => (M (i,k)).val<t) ⊆ Iio j := by
      intro k hk
      apply mem_Iio.mpr
      by_contra! hk'
      have := hm.monotone hk'
      have hh := (mem_filter.mp hk).2
      change (M (i,j)).val ≤ (M (i,k)).val at this
      omega
    have := card_le_card sub
    rw [Fin.card_Iio] at this
    unfold rowLength at hj
    omega
  · intro h
    have sub : Iic j ⊆ univ.filter fun k : Fin n => (M (i,k)).val<t := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hm.monotone (mem_Iic.mp hk)) h⟩
    have hh := card_le_card sub
    rw [Fin.card_Iic] at hh
    exact hh

theorem prefix_at_self {n : ℕ} (M : Filling n) (i : Fin 5)
    (hm : StrictMono (fun j : Fin n => M (i,j))) (j : Fin n) :
    rowLength M (M (i,j)).val i = j.val := by
  unfold rowLength
  rw [← Fin.card_Iio j]
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and,mem_Iio]
  exact hm.lt_iff_lt

/-- This checks a proposed arrival at every rank. The cell's column must be the
current length of its row, and the row above must already be long enough. -/
def checks {n : ℕ} (M : Filling n) : Prop :=
  ∀ (i : Fin 5) (j : Fin n),
    rowLength M (M (i,j)).val i = j.val ∧ allowed n (rowLength M (M (i,j)).val) i

theorem valid_iff_checks {n : ℕ} (M : Filling n) : Valid M ↔ checks M := by
  constructor
  · intro h
    have rows (i : Fin 5) : StrictMono (fun j : Fin n => M (i,j)) := by
      cases n with
      | zero => intro j; exact Fin.elim0 j
      | succ n =>
        apply Fin.strictMono_iff_lt_succ.mpr
        intro j
        exact (h i i j.castSucc j.succ).1 ⟨rfl,rfl⟩
    intro i j
    have hc := prefix_at_self M i (rows i) j
    refine ⟨hc, ?_, ?_⟩
    · rw [hc]; exact j.isLt
    · intro u hu
      rw [hc]
      by_cases hj : j.val+1<n
      · let k : Fin n := ⟨j.val+1,hj⟩
        have hk := (h u i j k).2.2.2 ⟨hu,rfl⟩
        have he := (below_iff M u (rows u) k (M (i,j)).val).mpr hk
        change j.val+1 < _ at he
        omega
      · have hk := (h u i j j).2.1 ⟨hu,rfl⟩
        have he := (below_iff M u (rows u) j (M (i,j)).val).mpr hk
        omega
  · intro h
    have rows (i : Fin 5) : StrictMono (fun j : Fin n => M (i,j)) := by
      intro a b hab
      by_contra! hba
      have he := prefix_mono M (i:=i) (show (M (i,b)).val ≤ (M (i,a)).val from hba)
      rw [(h i a).1,(h i b).1] at he
      exact hab.not_ge he
    have covered {u i : Fin 5} (hi : i.val=u.val+1) (j k : Fin n) (hk : k.val≤j.val+1) :
        M (u,k) < M (i,j) := by
      have hcap := (h i j).2.2 u hi
      rw [(h i j).1] at hcap
      apply (below_iff M u (rows u) k (M (i,j)).val).mp
      have := k.isLt
      omega
    intro i i' j j'
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨rfl,he⟩; exact rows i (show j.val<j'.val by omega)
    · rintro ⟨he,rfl⟩; exact covered he j j (by omega)
    · rintro ⟨he,hj⟩; exact covered he j' j (by omega)
    · rintro ⟨he,hj⟩; exact covered he j j' (by omega)

theorem prefix_zero {n : ℕ} (M : Filling n) (i : Fin 5) : rowLength M 0 i = 0 := by
  simp [rowLength]

theorem prefix_final {n : ℕ} (M : Filling n) (i : Fin 5) : rowLength M (5*n) i = n := by
  simp [rowLength]

/-- The rank transition increases exactly one row by one, including at the last rank. -/
theorem prefix_succ {n : ℕ} (M : Filling n) (t : Fin (5*n)) (i : Fin 5) :
    rowLength M (t.val+1) i = rowLength M t.val i + if i=(M.symm t).1 then 1 else 0 := by
  obtain ⟨u,j,e⟩ : ∃ u j, M.symm t = (u,j) := ⟨_,_,rfl⟩
  have he : M (u,j) = t := by rw [← e, M.apply_symm_apply]
  let A := univ.filter fun k : Fin n => (M (i,k)).val < t.val
  let B := univ.filter fun k : Fin n => (M (i,k)).val < t.val+1
  change B.card = A.card+_
  simp only [e]
  by_cases hu : i=u
  · subst u
    have eq : B=insert j A := by
      ext k
      simp only [B,A,mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro h
        by_cases hk : M (i,k) = t
        · left; exact congrArg Prod.snd (M.injective (hk.trans he.symm))
        · right; have hk' : (M (i,k)).val ≠ t.val := fun z => hk (Fin.ext z); omega
      · rintro (rfl|hlt)
        · rw [he]; omega
        · omega
    have hj : j∉A := by simp [A,he]
    simp [eq,hj]
  · have eq : B=A := by
      ext k
      simp only [B,A,mem_filter,mem_univ,true_and]
      have hk : (M (i,k)).val ≠ t.val := by
        intro h
        exact hu (congrArg Prod.fst (M.injective ((Fin.ext h).trans he.symm)))
      omega
    simp [eq,hu]

#print axioms valid_iff_checks
#print axioms prefix_succ
end FiveRowPrefixes
