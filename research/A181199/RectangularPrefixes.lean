import ThreeRows

/-! At any rectangular height the four-direction fillings can be counted by walks
on vectors of row lengths. Every step appends the smallest unused label in one
row and checks its predecessors in the previous row. -/
namespace A181199.RectangularPrefixes
open Finset A181199.Interlacing
variable {m : ℕ}

open Classical in
noncomputable def tableaux (m n : ℕ) : ℕ :=
  (univ.filter (fun e : Fin m × Fin n ≃ Fin (m*n) => FourDirections e)).card

abbrev Filling (m n : ℕ) := Fin m × Fin n ≃ Fin (m*n)

/-- Length of row i just before rank t arrives. -/
def rowLength {n : ℕ} (M : Filling m n) (t : ℕ) (i : Fin m) : ℕ :=
  (univ.filter fun j : Fin n => (M (i,j)).val<t).card

/-- The initial row has no predecessor. At the last column, clip the upper-row
requirement to the width instead of asking for a column outside the board. -/
def allowed (n : ℕ) (v : Fin m → ℕ) (i : Fin m) : Prop :=
  v i < n ∧ ∀ u : Fin m, i.val = u.val+1 → min n (v i+2) ≤ v u

theorem prefix_mono {n : ℕ} (M : Filling m n) {s t : ℕ} (hst : s≤t) (i : Fin m) :
    rowLength M s i ≤ rowLength M t i := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hst⟩

private theorem below_iff {n : ℕ} (M : Filling m n) (i : Fin m)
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

theorem prefix_at_self {n : ℕ} (M : Filling m n) (i : Fin m)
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
def checks {n : ℕ} (M : Filling m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    rowLength M (M (i,j)).val i = j.val ∧ allowed n (rowLength M (M (i,j)).val) i

theorem valid_iff_checks {n : ℕ} (M : Filling m n) : FourDirections M ↔ checks M := by
  constructor
  · intro h
    have rows (i : Fin m) : StrictMono (fun j : Fin n => M (i,j)) := by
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
    have rows (i : Fin m) : StrictMono (fun j : Fin n => M (i,j)) := by
      intro a b hab
      by_contra! hba
      have he := prefix_mono M (i:=i) (show (M (i,b)).val ≤ (M (i,a)).val from hba)
      rw [(h i a).1,(h i b).1] at he
      exact hab.not_ge he
    have covered {u i : Fin m} (hi : i.val=u.val+1) (j k : Fin n) (hk : k.val≤j.val+1) :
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

theorem prefix_zero {n : ℕ} (M : Filling m n) (i : Fin m) : rowLength M 0 i = 0 := by
  simp [rowLength]

theorem prefix_final {n : ℕ} (M : Filling m n) (i : Fin m) : rowLength M (m*n) i = n := by
  simp [rowLength]

/-- The rank transition increases exactly one row by one, including at the last rank. -/
theorem prefix_succ {n : ℕ} (M : Filling m n) (t : Fin (m*n)) (i : Fin m) :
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


abbrev RowWord (m n : ℕ) := Fin (m*n) → Fin m

def rowWord {n : ℕ} (M : Filling m n) : RowWord m n := fun t => (M.symm t).1

def times {n : ℕ} (w : RowWord m n) (i : Fin m) := univ.filter fun t => w t=i

def state {n : ℕ} (w : RowWord m n) (t : ℕ) (i : Fin m) :=
  ((times w i).filter fun rank => rank.val<t).card

def Balanced {n : ℕ} (w : RowWord m n) := ∀ i, (times w i).card=n

def Legal {n : ℕ} (w : RowWord m n) :=
  Balanced w ∧ ∀ t, allowed n (state w t.val) (w t)

instance {n : ℕ} : DecidablePred (Legal (m:=m) (n:=n)) := fun w => by
  unfold Legal Balanced allowed
  infer_instance

/-- Passing to the word preserves every one of the prefix coordinates. -/
theorem state_rowWord {n : ℕ} (M : Filling m n) (t : ℕ) (i : Fin m) :
    state (rowWord M) t i = rowLength M t i := by
  apply Finset.card_bij' (fun x _ => (M.symm x).2) (fun j _ => M (i,j))
  · intro x hx
    simp only [times,mem_filter,mem_univ,true_and] at hx
    have hi : (M.symm x).1 = i := hx.1
    exact mem_filter.mpr ⟨mem_univ _, by rw [← hi,Prod.mk.eta,M.apply_symm_apply]; exact hx.2⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [rowWord]⟩,(mem_filter.mp hj).2⟩
  · intro x hx
    have hi : (M.symm x).1=i := (mem_filter.mp (mem_filter.mp hx).1).2
    rw [← hi,Prod.mk.eta,M.apply_symm_apply]
  · intro j hj
    simp

theorem rowWord_balanced {n : ℕ} (M : Filling m n) : Balanced (rowWord M) := by
  intro i
  have e := state_rowWord M (m*n) i
  simpa [state,prefix_final] using e

theorem legal_of_valid {n : ℕ} {M : Filling m n} (h : FourDirections M) : Legal (rowWord M) := by
  refine ⟨rowWord_balanced M,?_⟩
  intro t
  obtain ⟨i,j,e⟩ : ∃ i j, M.symm t=(i,j) := ⟨_,_,rfl⟩
  have et : M (i,j)=t := by rw [← e,M.apply_symm_apply]
  have hh := ((valid_iff_checks M).mp h i j).2
  rw [et] at hh
  simpa only [funext (state_rowWord M t.val),rowWord,e] using hh

private theorem word_row {n : ℕ} (w : RowWord m n) (b : Balanced w)
    (i : Fin m) (j : Fin n) : w ((times w i).orderEmbOfFin (b i) j)=i :=
  (mem_filter.mp ((times w i).orderEmbOfFin_mem (b i) j)).2

private noncomputable def fromWord {n : ℕ} (w : RowWord m n) (b : Balanced w) : Filling m n :=
  Equiv.ofBijective (fun a => (times w a.1).orderEmbOfFin (b a.1) a.2) (by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      change (times w i).orderEmbOfFin (b i) j=(times w k).orderEmbOfFin (b k) l at h
      have e := congrArg w h
      rw [word_row w b i j,word_row w b k l] at e
      subst k
      have ej := ((times w i).orderEmbOfFin (b i)).injective h
      simp [ej]
    · intro t
      let i := w t
      have ht : t∈times w i := mem_filter.mpr ⟨mem_univ _,rfl⟩
      let e := (times w i).orderIsoOfFin (b i)
      refine ⟨(i,e.symm ⟨t,ht⟩),?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩))

private theorem fromWord_row {n : ℕ} (w : RowWord m n) (b : Balanced w) (a : Fin m × Fin n) :
    w (fromWord w b a)=a.1 := word_row w b a.1 a.2

private theorem rowWord_fromWord {n : ℕ} (w : RowWord m n) (b : Balanced w) :
    rowWord (fromWord w b)=w := by
  funext t
  have hh := fromWord_row w b ((fromWord w b).symm t)
  simpa [rowWord] using hh.symm

private theorem valid_fromWord {n : ℕ} (w : RowWord m n) (h : Legal w) :
    FourDirections (fromWord w h.1) := by
  let M := fromWord w h.1
  apply (valid_iff_checks _).mpr
  intro i j
  have rows : StrictMono (fun x : Fin n => M (i,x)) :=
    ((times w i).orderEmbOfFin (h.1 i)).strictMono
  refine ⟨prefix_at_self M i rows j, ?_⟩
  let t := M (i,j)
  have erow : w t = i := fromWord_row w h.1 (i,j)
  have hw : rowWord M = w := rowWord_fromWord w h.1
  have hh := h.2 t
  rw [erow,← hw] at hh
  simpa only [funext (state_rowWord M t.val)] using hh

private theorem reconstruct_valid {n : ℕ} (M : Filling m n) (hm : FourDirections M) :
    fromWord (rowWord M) (rowWord_balanced M)=M := by
  apply Equiv.ext
  rintro ⟨i,j⟩
  have inc : StrictMono (fun k : Fin n => M (i,k)) := by
    cases n with
    | zero => intro k; exact Fin.elim0 k
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro k; exact (hm i i k.castSucc k.succ).1 ⟨rfl,rfl⟩
  have em : ∀ k : Fin n, M (i,k) ∈ times (rowWord M) i := by
    intro k; exact mem_filter.mpr ⟨mem_univ _, by simp [rowWord]⟩
  exact (congrFun (Finset.orderEmbOfFin_unique (rowWord_balanced M i) em inc) j).symm

/-- Count completed walks, with the upper-row test at each step, instead of matrix permutations. -/
theorem sequence_eq_word_count (n : ℕ) :
    tableaux m n = (univ.filter (Legal (m:=m) (n:=n))).card := by
  classical
  unfold tableaux
  exact Finset.card_bij' (fun M _ => rowWord M)
    (fun w hw => fromWord w (mem_filter.mp hw).2.1)
    (fun M h => mem_filter.mpr ⟨mem_univ _,legal_of_valid (mem_filter.mp h).2⟩)
    (fun w h => mem_filter.mpr ⟨mem_univ _,valid_fromWord w (mem_filter.mp h).2⟩)
    (fun M h => reconstruct_valid M (mem_filter.mp h).2)
    (fun w h => rowWord_fromWord w _)

#print axioms sequence_eq_word_count


abbrev Shape (m : ℕ) := Fin m → ℕ

instance allowedDec (n : ℕ) (v : Shape m) (i : Fin m) : Decidable (allowed n v i) := by
  unfold allowed
  infer_instance

def bump (v : Shape m) (i j : Fin m) := v j + if i=j then 1 else 0

def count (n : ℕ) : ℕ → Shape m → ℕ
  | 0, v => if ∀ i, v i=n then 1 else 0
  | t+1, v => ∑ i : Fin m, if allowed n v i then count n t (bump v i) else 0

private def visits {r : ℕ} (w : Fin r → Fin m) (t : ℕ) (i : Fin m) : ℕ :=
  ∑ a, if w a=i ∧ a.val<t then 1 else 0

private theorem state_eq_visits {n : ℕ} (w : RowWord m n) (t : ℕ) (i : Fin m) :
    state w t i = visits w t i := by
  simp only [state,times,card_filter,sum_filter,visits]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

private theorem visits_zero {r : ℕ} (w : Fin r → Fin m) (i : Fin m) : visits w 0 i=0 := by
  simp [visits]

private theorem visits_cons {r : ℕ} (w : Fin r → Fin m) (t : ℕ) (i j : Fin m) :
    visits (Fin.cons i w) (t+1) j = (if i=j then 1 else 0)+visits w t j := by
  unfold visits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    Nat.zero_lt_succ,and_true,Nat.add_lt_add_iff_right]

private def Complete (n : ℕ) {r : ℕ} (v : Shape m) (w : Fin r → Fin m) : Prop :=
  (∀ i, v i+visits w r i=n) ∧ ∀ t : Fin r,
    allowed n (fun i => v i+visits w t.val i) (w t)

private instance {n r : ℕ} (v : Shape m) (w : Fin r → Fin m) : Decidable (Complete n v w) := by
  unfold Complete
  infer_instance

private theorem complete_cons (n : ℕ) {r : ℕ} (v : Shape m) (j : Fin m) (w : Fin r → Fin m) :
    Complete n v (Fin.cons j w) ↔ allowed n v j ∧ Complete n (bump v j) w := by
  have he (t : ℕ) : (fun i => v i+visits (Fin.cons j w) (t+1) i) =
      (fun i => bump v j i + visits w t i) := by
    funext i
    rw [visits_cons,bump]
    omega
  constructor
  · rintro ⟨hf,hs⟩
    refine ⟨by simpa [visits_zero] using hs 0, ?_, ?_⟩
    · intro i
      rw [← congrFun (he r) i]
      exact hf i
    · intro t
      rw [← he]
      exact hs t.succ
  · rintro ⟨ha,hf,hs⟩
    refine ⟨?_,?_⟩
    · intro i
      rw [congrFun (he r) i]
      exact hf i
    · intro t
      refine Fin.cases ?_ (fun j' => ?_) t
      · simpa [visits_zero] using ha
      · change allowed n (fun i => v i + visits (Fin.cons j w) (j'.val+1) i) (w j')
        rw [he]
        exact hs j'

private theorem count_eq_words (n r : ℕ) (v : Shape m) :
    count n r v = ∑ w : Fin r → Fin m, if Complete n v w then 1 else 0 := by
  induction r generalizing v with
  | zero =>
    rw [Fintype.sum_subsingleton _ (fun i => Fin.elim0 i)]
    simp [count,Complete,visits_zero]
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => Fin m)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    unfold count
    apply sum_congr rfl
    intro i _
    by_cases ha : allowed n v i
    · rw [if_pos ha,ih]
      apply sum_congr rfl
      intro w _
      change (if Complete n (bump v i) w then 1 else 0) =
        if Complete n v (Fin.cons i w) then 1 else 0
      simp [complete_cons,ha]
    · rw [if_neg ha]
      symm
      apply sum_eq_zero
      intro w _
      change (if Complete n v (Fin.cons i w) then 1 else 0)=0
      simp [complete_cons,ha]

private theorem complete_iff_legal {n : ℕ} (w : RowWord m n) :
    Complete n (fun _ => 0) w ↔ Legal w := by
  have endCount (i : Fin m) : visits w (m*n) i = (times w i).card := by
    rw [← state_eq_visits]
    simp [state]
  simp only [Complete,Legal,Balanced,zero_add,endCount]
  simp only [fun t => funext (state_eq_visits w t)]

theorem sequence_eq_count (n : ℕ) : tableaux m n = count n (m*n) (fun _ : Fin m => 0) := by
  rw [sequence_eq_word_count,card_filter,count_eq_words]
  apply sum_congr rfl
  intro w hw
  simp only [complete_iff_legal]

#print axioms sequence_eq_count

end A181199.RectangularPrefixes
