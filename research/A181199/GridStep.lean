import PrefixCount

/-! One-step formulas for the five concrete row coordinates. These make each
child in a finite certificate a previously checked numeral-valued state. -/
namespace FiveRowPrefixes
open Finset

theorem grid_step (n r a b c d e : ℕ) :
    count n (r+1) ![a,b,c,d,e] =
      (if a<n then count n r ![a+1,b,c,d,e] else 0) +
      (if b<n ∧ min n (b+2)≤a then count n r ![a,b+1,c,d,e] else 0) +
      (if c<n ∧ min n (c+2)≤b then count n r ![a,b,c+1,d,e] else 0) +
      (if d<n ∧ min n (d+2)≤c then count n r ![a,b,c,d+1,e] else 0) +
      (if e<n ∧ min n (e+2)≤d then count n r ![a,b,c,d,e+1] else 0) := by
  have ha0 : allowed n ![a,b,c,d,e] 0 ↔ a<n := by
    simp [allowed]
  have hb0 : bump ![a,b,c,d,e] 0 = ![a+1,b,c,d,e] := by
    funext j; fin_cases j <;> simp [bump]
  have ha1 : allowed n ![a,b,c,d,e] 1 ↔ b<n ∧ min n (b+2)≤a := by
    simp [allowed]
  have hb1 : bump ![a,b,c,d,e] 1 = ![a,b+1,c,d,e] := by
    funext j; fin_cases j <;> simp [bump]
  have ha2 : allowed n ![a,b,c,d,e] 2 ↔ c<n ∧ min n (c+2)≤b := by
    simp [allowed, Fin.forall_fin_succ]
  have hb2 : bump ![a,b,c,d,e] 2 = ![a,b,c+1,d,e] := by
    funext j; fin_cases j <;> simp [bump]
  have ha3 : allowed n ![a,b,c,d,e] 3 ↔ d<n ∧ min n (d+2)≤c := by
    simp [allowed, Fin.forall_fin_succ]
  have hb3 : bump ![a,b,c,d,e] 3 = ![a,b,c,d+1,e] := by
    funext j; fin_cases j <;> simp [bump]
  have ha4 : allowed n ![a,b,c,d,e] 4 ↔ e<n ∧ min n (e+2)≤d := by
    simp [allowed, Fin.forall_fin_succ]
  have hb4 : bump ![a,b,c,d,e] 4 = ![a,b,c,d,e+1] := by
    funext j; fin_cases j <;> simp [bump]
  rw [count, Fin.sum_univ_five]
  simp only [ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4]

theorem full_grid (n : ℕ) : count n 0 ![n,n,n,n,n] = 1 := by
  simp only [count,ite_eq_left_iff]
  simp [Fin.forall_fin_succ]

theorem origin_grid : (fun _ : Fin 5 => 0 : Shape) = ![0,0,0,0,0] := by
  funext i; fin_cases i <;> rfl

end FiveRowPrefixes
