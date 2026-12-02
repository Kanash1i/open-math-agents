import PrefixSteps

/-! Equality between the official matrix count and the number of completed legal
row-choice words. Each word determines a unique filling by numbering its visits
to each row in increasing order of time. -/
namespace FiveRowPrefixes
open Finset OMA.S_oeis_a181199

abbrev RowWord (n : ℕ) := Fin (5*n) → Fin 5

def rowWord {n : ℕ} (M : Filling n) : RowWord n := fun t => (M.symm t).1

def times {n : ℕ} (w : RowWord n) (i : Fin 5) := univ.filter fun t => w t=i

def state {n : ℕ} (w : RowWord n) (t : ℕ) (i : Fin 5) :=
  ((times w i).filter fun rank => rank.val<t).card

def Balanced {n : ℕ} (w : RowWord n) := ∀ i, (times w i).card=n

def Legal {n : ℕ} (w : RowWord n) :=
  Balanced w ∧ ∀ t, allowed n (state w t.val) (w t)

instance {n : ℕ} : DecidablePred (Legal (n:=n)) := fun w => by
  unfold Legal Balanced allowed
  infer_instance

/-- Passing to the word preserves every one of the prefix coordinates. -/
theorem state_rowWord {n : ℕ} (M : Filling n) (t : ℕ) (i : Fin 5) :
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

theorem rowWord_balanced {n : ℕ} (M : Filling n) : Balanced (rowWord M) := by
  intro i
  have e := state_rowWord M (5*n) i
  simpa [state,prefix_final] using e

theorem legal_of_valid {n : ℕ} {M : Filling n} (h : Valid M) : Legal (rowWord M) := by
  refine ⟨rowWord_balanced M,?_⟩
  intro t
  obtain ⟨i,j,e⟩ : ∃ i j, M.symm t=(i,j) := ⟨_,_,rfl⟩
  have et : M (i,j)=t := by rw [← e,M.apply_symm_apply]
  have hh := ((valid_iff_checks M).mp h i j).2
  rw [et] at hh
  simpa only [funext (state_rowWord M t.val),rowWord,e] using hh

private theorem word_row {n : ℕ} (w : RowWord n) (b : Balanced w)
    (i : Fin 5) (j : Fin n) : w ((times w i).orderEmbOfFin (b i) j)=i :=
  (mem_filter.mp ((times w i).orderEmbOfFin_mem (b i) j)).2

private noncomputable def fromWord {n : ℕ} (w : RowWord n) (b : Balanced w) : Filling n :=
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

private theorem fromWord_row {n : ℕ} (w : RowWord n) (b : Balanced w) (a : Fin 5 × Fin n) :
    w (fromWord w b a)=a.1 := word_row w b a.1 a.2

private theorem rowWord_fromWord {n : ℕ} (w : RowWord n) (b : Balanced w) :
    rowWord (fromWord w b)=w := by
  funext t
  have hh := fromWord_row w b ((fromWord w b).symm t)
  simpa [rowWord] using hh.symm

private theorem valid_fromWord {n : ℕ} (w : RowWord n) (h : Legal w) :
    Valid (fromWord w h.1) := by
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

private theorem reconstruct_valid {n : ℕ} (M : Filling n) (hm : Valid M) :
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
    a n = (univ.filter (Legal (n:=n))).card := by
  classical
  unfold a
  exact Finset.card_bij' (fun M _ => rowWord M)
    (fun w hw => fromWord w (mem_filter.mp hw).2.1)
    (fun M h => mem_filter.mpr ⟨mem_univ _,legal_of_valid (mem_filter.mp h).2⟩)
    (fun w h => mem_filter.mpr ⟨mem_univ _,valid_fromWord w (mem_filter.mp h).2⟩)
    (fun M h => reconstruct_valid M (mem_filter.mp h).2)
    (fun w h => rowWord_fromWord w _)

#print axioms sequence_eq_word_count
end FiveRowPrefixes
