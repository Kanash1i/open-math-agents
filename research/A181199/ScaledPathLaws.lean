import ScaledRaising
import PathExpression

namespace A181199.Paths
open Finset
open A181199.PathExpression (Shift Laws)

def shiftedExponent (n : ℕ) (s : Shift) (k : ℕ) : ℕ :=
  ((n:ℤ) + s[k]?.getD 0).toNat

noncomputable def scaledShift (n : ℕ) (s : Shift) :=
  scaledI n s.length (shiftedExponent n s)

private theorem shift_valid {n : ℕ} {s : Shift} (valid : ∀ c∈s, 0 ≤ (n:ℤ)+c) (i : ℕ) :
    0 ≤ (n:ℤ) + s[i]?.getD 0 := by
  by_cases h : i < s.length
  · rw [List.getElem?_eq_getElem h]; exact valid _ (List.getElem_mem h)
  · simp [List.getElem?_eq_none (by omega : s.length ≤ i)]

private theorem shift_bump {n i : ℕ} {s : Shift} (hi : i < s.length)
    (valid : ∀ c∈s, 0≤(n:ℤ)+c) :
    shiftedExponent n (PathExpression.bump s i) =
      Function.update (shiftedExponent n s) i (shiftedExponent n s i+1) := by
  funext k
  by_cases e : i=k
  · subst k
    simp only [shiftedExponent,PathExpression.bump,List.getElem?_modify_eq,List.getElem?_eq_getElem hi,
      Option.getD_some,Function.update_self]
    change ((n:ℤ) + (s[i]+1)).toNat = ((n:ℤ)+s[i]).toNat+1
    have hv := valid _ (List.getElem_mem hi)
    omega
  · simp [shiftedExponent,PathExpression.bump,List.getElem?_modify_ne _ _ e,Function.update_of_ne (Ne.symm e)]

private theorem raise_list {n i : ℕ} {s : Shift} (hi : i < s.length)
    (valid : ∀ c∈s, 0≤(n:ℤ)+c) :
    scaledShift n (PathExpression.bump s i) =
      scaledI n s.length (Function.update (shiftedExponent n s) i (shiftedExponent n s i+1)) := by
  rw [scaledShift,shift_bump hi valid]
  simp [PathExpression.bump]

private theorem left_list {n j : ℕ} {s : Shift} (hj : j < s.length-1)
    (valid : ∀ c∈s, 0≤(n:ℤ)+c) :
    scaledShift n (PathExpression.left s j) = scaledI n (j+1) (leftP (shiftedExponent n s) j) := by
  have len : (s.take (j+1)).length = j+1 := by simp [Nat.min_eq_left (show j+1 ≤ s.length by omega)]
  rw [PathExpression.left, raise_list (by omega) (fun c hc => valid c (List.mem_of_mem_take hc)),len]
  apply scaledI_congr
  intro k hk
  have he : shiftedExponent n (s.take (j+1)) k = shiftedExponent n s k := by
    simp only [shiftedExponent,List.getElem?_take_of_lt hk]
  by_cases h : k=j
  · subst k; simp [leftP,he]
  · simp [leftP,h,he]

private theorem right_list {n j : ℕ} {s : Shift} (hj : j < s.length-1)
    (valid : ∀ c∈s, 0≤(n:ℤ)+c) :
    scaledShift n (PathExpression.right s j) =
      scaledI n (s.length-(j+1)) (rightP (shiftedExponent n s) j) := by
  have len : (s.drop (j+1)).length = s.length-(j+1) := by simp
  rw [PathExpression.right,raise_list (by omega) (fun c hc => valid c (List.mem_of_mem_drop hc)),len]
  apply scaledI_congr
  intro k hk
  have he (a : ℕ) : shiftedExponent n (s.drop (j+1)) a = shiftedExponent n s (j+1+a) := by
    simp only [shiftedExponent,List.getElem?_drop]
  by_cases h : k=0
  · subst k; simp [rightP,he]
  · simp [rightP,h,he]

private theorem factorial_up (n k : ℕ) :
    (n.factorial:ℝ) * (∏ j ∈ range k, ((n:ℝ)+j+1)) = (n+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,←mul_assoc,ih,Nat.add_succ,Nat.factorial_succ]
    push_cast
    ring

private theorem factorial_down (n k : ℕ) (hk : k ≤ n) :
    ((n-k).factorial:ℝ) * (∏ j ∈ range k, ((n:ℝ)-j)) = n.factorial := by
  have eq := Nat.factorial_mul_descFactorial hk
  rw [Nat.descFactorial_eq_prod_range] at eq
  have cast : (∏ j ∈ range k, (((n-j:ℕ):ℝ))) = ∏ j ∈ range k, ((n:ℝ)-j) := by
    apply prod_congr rfl
    intro j hj
    exact Nat.cast_sub ((mem_range.mp hj).le.trans hk)
  rw [←cast]
  exact_mod_cast eq

theorem scaled_single (n : ℕ) (c : ℤ) (hv : 0≤(n:ℤ)+c) :
    scaledShift n [c] = PathExpression.single n c := by
  rw [scaledShift,show [c].length=1 by rfl,scaledI_one,PathExpression.single]
  simp only [shiftedExponent,List.getElem?_cons_zero,Option.getD_some]
  by_cases h : 0 ≤ c
  · rw [if_pos h,show ((n:ℤ)+c).toNat = n+c.toNat by omega,←factorial_up]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  · have hk : (-c).toNat ≤ n := by omega
    rw [if_neg h,show ((n:ℤ)+c).toNat = n-(-c).toNat by omega]
    apply (div_eq_iff (by positivity : (((n-(-c).toNat).factorial):ℝ) ≠ 0)).mpr
    rw [mul_comm,factorial_down n _ hk]

theorem scaled_reverse_list (n : ℕ) (s : Shift) : scaledShift n s = scaledShift n s.reverse := by
  simp only [scaledShift,List.length_reverse]
  rw [←scaledI_reverse n s.length (shiftedExponent n s)]
  apply scaledI_congr
  intro k hk
  have hr : k < s.reverse.length := by simpa using hk
  have ha : s.length-1-k < s.length := by omega
  simp [reversedP,shiftedExponent,List.getElem?_eq_getElem hr,List.getElem?_eq_getElem ha,List.getElem_reverse]

private theorem edgeMass_shift {n : ℕ} {s : Shift} (valid : ∀ c∈s, 0≤(n:ℤ)+c) (h : ℕ) :
    edgeMass (shiftedExponent n s) h = PathExpression.weight n s h := by
  unfold edgeMass shiftedExponent PathExpression.weight
  have e := Int.toNat_of_nonneg (shift_valid valid h)
  have c : (((((n:ℤ)+s[h]?.getD 0).toNat:ℕ):ℝ)) = (((n:ℤ)+s[h]?.getD 0:ℤ):ℝ) := by exact_mod_cast e
  rw [c]
  push_cast
  rfl

theorem scaledPathLaws (n : ℕ) : Laws n (scaledShift n) := by
  refine ⟨scaled_single n,fun s _ _ => scaled_reverse_list n s,?_⟩
  intro s i _ hi valid
  rw [raise_list hi valid,scaledI_raise n hi]
  unfold PathExpression.rule
  have tot : totalMass s.length (shiftedExponent n s) = PathExpression.total n s := by
    simp only [totalMass,PathExpression.total,edgeMass_shift valid]
  have fac (j : ℕ) : cutFactor s.length i j (shiftedExponent n s) = PathExpression.factor n s i j := by
    simp only [cutFactor,PathExpression.factor,tot,edgeMass_shift valid]
  simp only [tot,fac,scaledShift]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [←left_list j.isLt valid,←right_list j.isLt valid]
  rfl

#print axioms scaledPathLaws
end A181199.Paths
