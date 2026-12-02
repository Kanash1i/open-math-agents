import PrefixWords

/-! A finite recursion for A181199. The remaining number of arrivals decreases
at every transition, and each possible next row has exactly one successor state. -/
namespace FiveRowPrefixes
open Finset OMA.S_oeis_a181199

abbrev Shape := Fin 5 → ℕ

instance allowedDec (n : ℕ) (v : Shape) (i : Fin 5) : Decidable (allowed n v i) := by
  unfold allowed
  infer_instance

def bump (v : Shape) (i j : Fin 5) := v j + if i=j then 1 else 0

def count (n : ℕ) : ℕ → Shape → ℕ
  | 0, v => if ∀ i, v i=n then 1 else 0
  | t+1, v => ∑ i : Fin 5, if allowed n v i then count n t (bump v i) else 0

private def visits {r : ℕ} (w : Fin r → Fin 5) (t : ℕ) (i : Fin 5) : ℕ :=
  ∑ a, if w a=i ∧ a.val<t then 1 else 0

private theorem state_eq_visits {n : ℕ} (w : RowWord n) (t : ℕ) (i : Fin 5) :
    state w t i = visits w t i := by
  simp only [state,times,card_filter,sum_filter,visits]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

private theorem visits_zero {r : ℕ} (w : Fin r → Fin 5) (i : Fin 5) : visits w 0 i=0 := by
  simp [visits]

private theorem visits_cons {r : ℕ} (w : Fin r → Fin 5) (t : ℕ) (i j : Fin 5) :
    visits (Fin.cons i w) (t+1) j = (if i=j then 1 else 0)+visits w t j := by
  unfold visits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    Nat.zero_lt_succ,and_true,Nat.add_lt_add_iff_right]

private def Complete (n : ℕ) {r : ℕ} (v : Shape) (w : Fin r → Fin 5) : Prop :=
  (∀ i, v i+visits w r i=n) ∧ ∀ t : Fin r,
    allowed n (fun i => v i+visits w t.val i) (w t)

private instance {n r : ℕ} (v : Shape) (w : Fin r → Fin 5) : Decidable (Complete n v w) := by
  unfold Complete
  infer_instance

private theorem complete_cons (n : ℕ) {r : ℕ} (v : Shape) (j : Fin 5) (w : Fin r → Fin 5) :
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

private theorem count_eq_words (n r : ℕ) (v : Shape) :
    count n r v = ∑ w : Fin r → Fin 5, if Complete n v w then 1 else 0 := by
  induction r generalizing v with
  | zero =>
    rw [Fintype.sum_subsingleton _ (fun i => Fin.elim0 i)]
    simp [count,Complete,visits_zero]
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => Fin 5)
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

private theorem complete_iff_legal {n : ℕ} (w : RowWord n) :
    Complete n (fun _ => 0) w ↔ Legal w := by
  have endCount (i : Fin 5) : visits w (5*n) i = (times w i).card := by
    rw [← state_eq_visits]
    simp [state]
  simp only [Complete,Legal,Balanced,zero_add,endCount]
  simp only [fun t => funext (state_eq_visits w t)]

theorem sequence_eq_count (n : ℕ) : a n = count n (5*n) (fun _ => 0) := by
  rw [sequence_eq_word_count,card_filter,count_eq_words]
  apply sum_congr rfl
  intro w hw
  simp only [complete_iff_legal]

#print axioms sequence_eq_count
end FiveRowPrefixes
