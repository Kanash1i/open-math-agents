import Mathlib

/-! Algebraic elimination in §3 of minimumnz's A181199 proof.
The two analytic input equations are the weighted-endpoint and first-difference rules. -/
namespace A181199.Paths
open Finset

private theorem jump_sum {K : Type*} [AddCommGroup K] {l : ℕ} (U jump : ℕ → K)
    (diff : ∀ j, j + 1 < l → U (j + 1) - U j = jump j)
    {i : ℕ} (hi : i < l) : U i = U 0 + ∑ j ∈ range i, jump j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ← add_assoc, ← ih (by omega)]
    have h := diff i hi
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

private theorem exchange_tails {K : Type*} [CommRing K] (l : ℕ) (w jump : ℕ → K) :
    ∑ i ∈ range l, w i * (∑ j ∈ range i, jump j) =
      ∑ j ∈ range l, (∑ i ∈ range l, if j < i then w i else 0) * jump j := by
  calc
    _ = ∑ i ∈ range l, ∑ j ∈ range l, if j < i then w i * jump j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum, ← sum_filter]
      congr 1
      ext j
      simp only [mem_range, mem_filter]
      have := mem_range.mp hi
      omega
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      split <;> simp_all

/-- Solves a weighted sum and every adjacent difference simultaneously.
Here jump j is minus the signed product of the two shorter path integrals. -/
theorem solve_raising {K : Type*} [Field K] {l : ℕ} (U w jump : ℕ → K) (endpoint : K)
    (weighted : ∑ h ∈ range l, w h * U h = endpoint)
    (diff : ∀ j, j + 1 < l → U (j + 1) - U j = jump j)
    (hD : (∑ h ∈ range l, w h) ≠ 0) {i : ℕ} (hi : i < l) :
    U i = endpoint / (∑ h ∈ range l, w h) +
      ∑ j ∈ range l, ((if j < i then 1 else 0) -
        (∑ h ∈ range l, if j < h then w h else 0) / (∑ h ∈ range l, w h)) * jump j := by
  let D := ∑ h ∈ range l, w h
  let tails := fun j => ∑ h ∈ range l, if j < h then w h else 0
  have hbase : D * U 0 + ∑ j ∈ range l, tails j * jump j = endpoint := by
    rw [← weighted]
    calc
      _ = (∑ h ∈ range l, w h * U 0) + ∑ h ∈ range l, w h * (∑ j ∈ range h, jump j) := by
        simp only [D,tails,sum_mul,exchange_tails]
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro h hh
        rw [← mul_add, ← jump_sum U jump diff (mem_range.mp hh)]
  have hd : D ≠ 0 := hD
  have cut : (∑ j ∈ range l, (if j < i then (1:K) else 0) * jump j) =
             ∑ j ∈ range i, jump j := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  change U i = endpoint / D + ∑ j ∈ range l, _ * jump j
  simp_rw [sub_mul, div_mul_eq_mul_div]
  rw [sum_sub_distrib, cut, ← sum_div, jump_sum U jump diff hi]
  change U 0 + _ = endpoint / D + (_ - (∑ j ∈ range l, tails j * jump j) / D)
  field_simp [hd]
  linear_combination hbase

/-- Exact signed form of equation (raise), including the range of internal vertices.
Specialize weight h to p_h + 1, split j to the product of its two shorter paths,
and raised h to the integral in which only edge h has been raised. -/
theorem pinned_raising {K : Type*} [Field K] {l : ℕ} (w raised split : ℕ → K) (b I : K)
    (weighted : ∑ h ∈ range l, w h * ((-1:K)^h * raised h) = b*I)
    (diff : ∀ j, j+1 < l → (-1:K)^(j+1)*raised (j+1) - (-1)^j*raised j = -((-1)^j*split j))
    (hD : (∑ h ∈ range l, w h) ≠ 0) {i : ℕ} (hi : i < l) :
    raised i = (-1:K)^i * ((b / (∑ h ∈ range l, w h)) * I -
      ∑ j ∈ range (l-1), ((if j < i then 1 else 0) -
        (∑ h ∈ range l, if j < h then w h else 0) / (∑ h ∈ range l, w h)) *
        ((-1)^j*split j)) := by
  let D := ∑ h ∈ range l, w h
  let term (j : ℕ) : K := ((if j < i then 1 else 0) -
        (∑ h ∈ range l, if j < h then w h else 0) / D) * ((-1)^j*split j)
  have last : term (l-1) = 0 := by
    have hnot : ¬ l-1 < i := by omega
    have tail : (∑ h ∈ range l, if l-1 < h then w h else 0) = 0 := by
      apply sum_eq_zero
      intro h hh
      rw [if_neg (by have := mem_range.mp hh; omega)]
    simp [term,hnot,tail]
  have sumshort : ∑ j ∈ range l, term j = ∑ j ∈ range (l-1), term j := by
    conv_lhs => rw [show l = (l-1)+1 by omega, sum_range_succ, last, add_zero]
  have eq := solve_raising (fun h => (-1:K)^h * raised h) w
    (fun j => -((-1:K)^j * split j)) (b*I) weighted diff hD hi
  simp only [mul_neg,sum_neg_distrib] at eq
  change (-1:K)^i * raised i = b*I/D + -(∑ j ∈ range l, term j) at eq
  rw [sumshort] at eq
  have hs : (-1:K)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  change raised i = (-1:K)^i * ((b / D)*I - ∑ j ∈ range (l-1), term j)
  calc
    raised i = (-1:K)^i * ((-1)^i * raised i) := by rw [←mul_assoc, hs, one_mul]
    _ = _ := by rw [eq]; ring

#print axioms pinned_raising
#print axioms solve_raising
end A181199.Paths
