import RectangularPrefixes

/-! Exact counts for the seven small widths needed by the mixed-height proof.
Each state refers to its admissible successors in the row-length recursion. -/
namespace A181199.ThreeWidthTable
open RectangularPrefixes

theorem grid_step (n r a b c : ℕ) :
    count n (r+1) ![a,b,c] =
      (if a<n then count n r ![a+1,b,c] else 0) +
      (if b<n ∧ min n (b+2)≤a then count n r ![a,b+1,c] else 0) +
      (if c<n ∧ min n (c+2)≤b then count n r ![a,b,c+1] else 0) := by
  have ha0 : allowed n ![a,b,c] 0 ↔ a<n := by simp [allowed]
  have ha1 : allowed n ![a,b,c] 1 ↔ b<n ∧ min n (b+2)≤a := by simp [allowed]
  have ha2 : allowed n ![a,b,c] 2 ↔ c<n ∧ min n (c+2)≤b := by simp [allowed, Fin.forall_fin_succ]
  have hb0 : bump ![a,b,c] 0 = ![a+1,b,c] := by funext i; fin_cases i <;> simp [bump]
  have hb1 : bump ![a,b,c] 1 = ![a,b+1,c] := by funext i; fin_cases i <;> simp [bump]
  have hb2 : bump ![a,b,c] 2 = ![a,b,c+1] := by funext i; fin_cases i <;> simp [bump]
  rw [count,Fin.sum_univ_three]
  simp only [ha0,hb0,ha1,hb1,ha2,hb2]

theorem full_grid (n : ℕ) : count n 0 ![n,n,n] = 1 := by simp [count,Fin.forall_fin_succ]

theorem origin_grid : (fun _ : Fin 3 => 0 : Shape 3) = ![0,0,0] := by funext i; fin_cases i <;> rfl

namespace W1

private theorem s_1_1_1 : count 1 0 ![1,1,1] = 1 := full_grid 1
private theorem s_1_1_0 : count 1 1 ![1,1,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_1_1]
private theorem s_1_0_0 : count 1 2 ![1,0,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_1_0]
private theorem s_0_0_0 : count 1 3 ![0,0,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 1 = 1 := by
  change tableaux 3 1 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W1

namespace W2

private theorem s_2_2_2 : count 2 0 ![2,2,2] = 1 := full_grid 2
private theorem s_2_2_1 : count 2 1 ![2,2,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_2_2]
private theorem s_2_2_0 : count 2 2 ![2,2,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_2_1]
private theorem s_2_1_0 : count 2 3 ![2,1,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_2_0]
private theorem s_2_0_0 : count 2 4 ![2,0,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_1_0]
private theorem s_1_0_0 : count 2 5 ![1,0,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_0_0]
private theorem s_0_0_0 : count 2 6 ![0,0,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 2 = 1 := by
  change tableaux 3 2 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W2

namespace W3

private theorem s_3_3_3 : count 3 0 ![3,3,3] = 1 := full_grid 3
private theorem s_3_3_2 : count 3 1 ![3,3,2] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_3_3]
private theorem s_3_3_1 : count 3 2 ![3,3,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_3_2]
private theorem s_3_3_0 : count 3 3 ![3,3,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_3_1]
private theorem s_3_2_1 : count 3 3 ![3,2,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_3_1]
private theorem s_3_2_0 : count 3 4 ![3,2,0] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_3_0, s_3_2_1]
private theorem s_3_1_0 : count 3 5 ![3,1,0] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_2_0]
private theorem s_3_0_0 : count 3 6 ![3,0,0] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_1_0]
private theorem s_2_1_0 : count 3 6 ![2,1,0] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_1_0]
private theorem s_2_0_0 : count 3 7 ![2,0,0] = 4 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_0_0, s_2_1_0]
private theorem s_1_0_0 : count 3 8 ![1,0,0] = 4 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_0_0]
private theorem s_0_0_0 : count 3 9 ![0,0,0] = 4 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 3 = 4 := by
  change tableaux 3 3 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W3

namespace W4

private theorem s_4_4_4 : count 4 0 ![4,4,4] = 1 := full_grid 4
private theorem s_4_4_3 : count 4 1 ![4,4,3] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_4]
private theorem s_4_4_2 : count 4 2 ![4,4,2] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_3]
private theorem s_4_4_1 : count 4 3 ![4,4,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_2]
private theorem s_4_4_0 : count 4 4 ![4,4,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_1]
private theorem s_4_3_2 : count 4 3 ![4,3,2] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_2]
private theorem s_4_3_1 : count 4 4 ![4,3,1] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_1, s_4_3_2]
private theorem s_4_3_0 : count 4 5 ![4,3,0] = 3 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_4_0, s_4_3_1]
private theorem s_4_2_1 : count 4 5 ![4,2,1] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_3_1]
private theorem s_4_2_0 : count 4 6 ![4,2,0] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_3_0, s_4_2_1]
private theorem s_4_1_0 : count 4 7 ![4,1,0] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_0]
private theorem s_4_0_0 : count 4 8 ![4,0,0] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_1_0]
private theorem s_3_2_1 : count 4 6 ![3,2,1] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_1]
private theorem s_3_2_0 : count 4 7 ![3,2,0] = 7 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_0, s_3_2_1]
private theorem s_3_1_0 : count 4 8 ![3,1,0] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_1_0, s_3_2_0]
private theorem s_3_0_0 : count 4 9 ![3,0,0] = 17 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_0_0, s_3_1_0]
private theorem s_2_1_0 : count 4 9 ![2,1,0] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_1_0]
private theorem s_2_0_0 : count 4 10 ![2,0,0] = 29 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_0_0, s_2_1_0]
private theorem s_1_0_0 : count 4 11 ![1,0,0] = 29 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_0_0]
private theorem s_0_0_0 : count 4 12 ![0,0,0] = 29 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 4 = 29 := by
  change tableaux 3 4 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W4

namespace W5

private theorem s_5_5_5 : count 5 0 ![5,5,5] = 1 := full_grid 5
private theorem s_5_5_4 : count 5 1 ![5,5,4] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_5]
private theorem s_5_5_3 : count 5 2 ![5,5,3] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_4]
private theorem s_5_5_2 : count 5 3 ![5,5,2] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_3]
private theorem s_5_5_1 : count 5 4 ![5,5,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_2]
private theorem s_5_5_0 : count 5 5 ![5,5,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_1]
private theorem s_5_4_3 : count 5 3 ![5,4,3] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_3]
private theorem s_5_4_2 : count 5 4 ![5,4,2] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_2, s_5_4_3]
private theorem s_5_4_1 : count 5 5 ![5,4,1] = 3 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_1, s_5_4_2]
private theorem s_5_4_0 : count 5 6 ![5,4,0] = 4 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_5_0, s_5_4_1]
private theorem s_5_3_2 : count 5 5 ![5,3,2] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_4_2]
private theorem s_5_3_1 : count 5 6 ![5,3,1] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_4_1, s_5_3_2]
private theorem s_5_3_0 : count 5 7 ![5,3,0] = 9 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_4_0, s_5_3_1]
private theorem s_5_2_1 : count 5 7 ![5,2,1] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_1]
private theorem s_5_2_0 : count 5 8 ![5,2,0] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_0, s_5_2_1]
private theorem s_5_1_0 : count 5 9 ![5,1,0] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_2_0]
private theorem s_5_0_0 : count 5 10 ![5,0,0] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_1_0]
private theorem s_4_3_2 : count 5 6 ![4,3,2] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_2]
private theorem s_4_3_1 : count 5 7 ![4,3,1] = 7 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_1, s_4_3_2]
private theorem s_4_3_0 : count 5 8 ![4,3,0] = 16 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_0, s_4_3_1]
private theorem s_4_2_1 : count 5 8 ![4,2,1] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_2_1, s_4_3_1]
private theorem s_4_2_0 : count 5 9 ![4,2,0] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_5_2_0, s_4_3_0, s_4_2_1]
private theorem s_4_1_0 : count 5 10 ![4,1,0] = 56 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_1_0, s_4_2_0]
private theorem s_4_0_0 : count 5 11 ![4,0,0] = 70 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_0_0, s_4_1_0]
private theorem s_3_2_1 : count 5 9 ![3,2,1] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_1]
private theorem s_3_2_0 : count 5 10 ![3,2,0] = 54 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_0, s_3_2_1]
private theorem s_3_1_0 : count 5 11 ![3,1,0] = 110 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_1_0, s_3_2_0]
private theorem s_3_0_0 : count 5 12 ![3,0,0] = 180 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_0_0, s_3_1_0]
private theorem s_2_1_0 : count 5 12 ![2,1,0] = 110 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_1_0]
private theorem s_2_0_0 : count 5 13 ![2,0,0] = 290 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_0_0, s_2_1_0]
private theorem s_1_0_0 : count 5 14 ![1,0,0] = 290 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_0_0]
private theorem s_0_0_0 : count 5 15 ![0,0,0] = 290 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 5 = 290 := by
  change tableaux 3 5 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W5

namespace W6

private theorem s_6_6_6 : count 6 0 ![6,6,6] = 1 := full_grid 6
private theorem s_6_6_5 : count 6 1 ![6,6,5] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_6]
private theorem s_6_6_4 : count 6 2 ![6,6,4] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_5]
private theorem s_6_6_3 : count 6 3 ![6,6,3] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_4]
private theorem s_6_6_2 : count 6 4 ![6,6,2] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_3]
private theorem s_6_6_1 : count 6 5 ![6,6,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_2]
private theorem s_6_6_0 : count 6 6 ![6,6,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_1]
private theorem s_6_5_4 : count 6 3 ![6,5,4] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_4]
private theorem s_6_5_3 : count 6 4 ![6,5,3] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_3, s_6_5_4]
private theorem s_6_5_2 : count 6 5 ![6,5,2] = 3 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_2, s_6_5_3]
private theorem s_6_5_1 : count 6 6 ![6,5,1] = 4 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_1, s_6_5_2]
private theorem s_6_5_0 : count 6 7 ![6,5,0] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_6_0, s_6_5_1]
private theorem s_6_4_3 : count 6 5 ![6,4,3] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_5_3]
private theorem s_6_4_2 : count 6 6 ![6,4,2] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_5_2, s_6_4_3]
private theorem s_6_4_1 : count 6 7 ![6,4,1] = 9 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_5_1, s_6_4_2]
private theorem s_6_4_0 : count 6 8 ![6,4,0] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_5_0, s_6_4_1]
private theorem s_6_3_2 : count 6 7 ![6,3,2] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_2]
private theorem s_6_3_1 : count 6 8 ![6,3,1] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_1, s_6_3_2]
private theorem s_6_3_0 : count 6 9 ![6,3,0] = 28 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_0, s_6_3_1]
private theorem s_6_2_1 : count 6 9 ![6,2,1] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_3_1]
private theorem s_6_2_0 : count 6 10 ![6,2,0] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_3_0, s_6_2_1]
private theorem s_6_1_0 : count 6 11 ![6,1,0] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_2_0]
private theorem s_6_0_0 : count 6 12 ![6,0,0] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_1_0]
private theorem s_5_4_3 : count 6 6 ![5,4,3] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_3]
private theorem s_5_4_2 : count 6 7 ![5,4,2] = 7 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_2, s_5_4_3]
private theorem s_5_4_1 : count 6 8 ![5,4,1] = 16 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_1, s_5_4_2]
private theorem s_5_4_0 : count 6 9 ![5,4,0] = 30 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_0, s_5_4_1]
private theorem s_5_3_2 : count 6 8 ![5,3,2] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_3_2, s_5_4_2]
private theorem s_5_3_1 : count 6 9 ![5,3,1] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_6_3_1, s_5_4_1, s_5_3_2]
private theorem s_5_3_0 : count 6 10 ![5,3,0] = 100 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_6_3_0, s_5_4_0, s_5_3_1]
private theorem s_5_2_1 : count 6 10 ![5,2,1] = 56 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_2_1, s_5_3_1]
private theorem s_5_2_0 : count 6 11 ![5,2,0] = 198 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_6_2_0, s_5_3_0, s_5_2_1]
private theorem s_5_1_0 : count 6 12 ![5,1,0] = 240 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_1_0, s_5_2_0]
private theorem s_5_0_0 : count 6 13 ![5,0,0] = 282 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_0_0, s_5_1_0]
private theorem s_4_3_2 : count 6 9 ![4,3,2] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_2]
private theorem s_4_3_1 : count 6 10 ![4,3,1] = 54 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_1, s_4_3_2]
private theorem s_4_3_0 : count 6 11 ![4,3,0] = 154 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_0, s_4_3_1]
private theorem s_4_2_1 : count 6 11 ![4,2,1] = 110 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_2_1, s_4_3_1]
private theorem s_4_2_0 : count 6 12 ![4,2,0] = 462 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_5_2_0, s_4_3_0, s_4_2_1]
private theorem s_4_1_0 : count 6 13 ![4,1,0] = 702 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_1_0, s_4_2_0]
private theorem s_4_0_0 : count 6 14 ![4,0,0] = 984 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_0_0, s_4_1_0]
private theorem s_3_2_1 : count 6 12 ![3,2,1] = 110 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_1]
private theorem s_3_2_0 : count 6 13 ![3,2,0] = 572 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_0, s_3_2_1]
private theorem s_3_1_0 : count 6 14 ![3,1,0] = 1274 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_1_0, s_3_2_0]
private theorem s_3_0_0 : count 6 15 ![3,0,0] = 2258 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_0_0, s_3_1_0]
private theorem s_2_1_0 : count 6 15 ![2,1,0] = 1274 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_1_0]
private theorem s_2_0_0 : count 6 16 ![2,0,0] = 3532 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_0_0, s_2_1_0]
private theorem s_1_0_0 : count 6 17 ![1,0,0] = 3532 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_0_0]
private theorem s_0_0_0 : count 6 18 ![0,0,0] = 3532 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 6 = 3532 := by
  change tableaux 3 6 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W6

namespace W7

private theorem s_7_7_7 : count 7 0 ![7,7,7] = 1 := full_grid 7
private theorem s_7_7_6 : count 7 1 ![7,7,6] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_7]
private theorem s_7_7_5 : count 7 2 ![7,7,5] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_6]
private theorem s_7_7_4 : count 7 3 ![7,7,4] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_5]
private theorem s_7_7_3 : count 7 4 ![7,7,3] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_4]
private theorem s_7_7_2 : count 7 5 ![7,7,2] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_3]
private theorem s_7_7_1 : count 7 6 ![7,7,1] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_2]
private theorem s_7_7_0 : count 7 7 ![7,7,0] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_1]
private theorem s_7_6_5 : count 7 3 ![7,6,5] = 1 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_5]
private theorem s_7_6_4 : count 7 4 ![7,6,4] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_4, s_7_6_5]
private theorem s_7_6_3 : count 7 5 ![7,6,3] = 3 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_3, s_7_6_4]
private theorem s_7_6_2 : count 7 6 ![7,6,2] = 4 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_2, s_7_6_3]
private theorem s_7_6_1 : count 7 7 ![7,6,1] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_1, s_7_6_2]
private theorem s_7_6_0 : count 7 8 ![7,6,0] = 6 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_7_0, s_7_6_1]
private theorem s_7_5_4 : count 7 5 ![7,5,4] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_6_4]
private theorem s_7_5_3 : count 7 6 ![7,5,3] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_6_3, s_7_5_4]
private theorem s_7_5_2 : count 7 7 ![7,5,2] = 9 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_6_2, s_7_5_3]
private theorem s_7_5_1 : count 7 8 ![7,5,1] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_6_1, s_7_5_2]
private theorem s_7_5_0 : count 7 9 ![7,5,0] = 20 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_6_0, s_7_5_1]
private theorem s_7_4_3 : count 7 7 ![7,4,3] = 5 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_3]
private theorem s_7_4_2 : count 7 8 ![7,4,2] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_2, s_7_4_3]
private theorem s_7_4_1 : count 7 9 ![7,4,1] = 28 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_1, s_7_4_2]
private theorem s_7_4_0 : count 7 10 ![7,4,0] = 48 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_0, s_7_4_1]
private theorem s_7_3_2 : count 7 9 ![7,3,2] = 14 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_4_2]
private theorem s_7_3_1 : count 7 10 ![7,3,1] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_4_1, s_7_3_2]
private theorem s_7_3_0 : count 7 11 ![7,3,0] = 90 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_4_0, s_7_3_1]
private theorem s_7_2_1 : count 7 11 ![7,2,1] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_3_1]
private theorem s_7_2_0 : count 7 12 ![7,2,0] = 132 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_3_0, s_7_2_1]
private theorem s_7_1_0 : count 7 13 ![7,1,0] = 132 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_2_0]
private theorem s_7_0_0 : count 7 14 ![7,0,0] = 132 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_1_0]
private theorem s_6_5_4 : count 7 6 ![6,5,4] = 2 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_4]
private theorem s_6_5_3 : count 7 7 ![6,5,3] = 7 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_3, s_6_5_4]
private theorem s_6_5_2 : count 7 8 ![6,5,2] = 16 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_2, s_6_5_3]
private theorem s_6_5_1 : count 7 9 ![6,5,1] = 30 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_1, s_6_5_2]
private theorem s_6_5_0 : count 7 10 ![6,5,0] = 50 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_5_0, s_6_5_1]
private theorem s_6_4_3 : count 7 8 ![6,4,3] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_4_3, s_6_5_3]
private theorem s_6_4_2 : count 7 9 ![6,4,2] = 42 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_7_4_2, s_6_5_2, s_6_4_3]
private theorem s_6_4_1 : count 7 10 ![6,4,1] = 100 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_7_4_1, s_6_5_1, s_6_4_2]
private theorem s_6_4_0 : count 7 11 ![6,4,0] = 198 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_7_4_0, s_6_5_0, s_6_4_1]
private theorem s_6_3_2 : count 7 10 ![6,3,2] = 56 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_3_2, s_6_4_2]
private theorem s_6_3_1 : count 7 11 ![6,3,1] = 198 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_7_3_1, s_6_4_1, s_6_3_2]
private theorem s_6_3_0 : count 7 12 ![6,3,0] = 486 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_7_3_0, s_6_4_0, s_6_3_1]
private theorem s_6_2_1 : count 7 12 ![6,2,1] = 240 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_2_1, s_6_3_1]
private theorem s_6_2_0 : count 7 13 ![6,2,0] = 858 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_7_2_0, s_6_3_0, s_6_2_1]
private theorem s_6_1_0 : count 7 14 ![6,1,0] = 990 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_1_0, s_6_2_0]
private theorem s_6_0_0 : count 7 15 ![6,0,0] = 1122 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_7_0_0, s_6_1_0]
private theorem s_5_4_3 : count 7 9 ![5,4,3] = 12 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_3]
private theorem s_5_4_2 : count 7 10 ![5,4,2] = 54 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_2, s_5_4_3]
private theorem s_5_4_1 : count 7 11 ![5,4,1] = 154 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_1, s_5_4_2]
private theorem s_5_4_0 : count 7 12 ![5,4,0] = 352 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_4_0, s_5_4_1]
private theorem s_5_3_2 : count 7 11 ![5,3,2] = 110 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_3_2, s_5_4_2]
private theorem s_5_3_1 : count 7 12 ![5,3,1] = 462 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_6_3_1, s_5_4_1, s_5_3_2]
private theorem s_5_3_0 : count 7 13 ![5,3,0] = 1300 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_6_3_0, s_5_4_0, s_5_3_1]
private theorem s_5_2_1 : count 7 13 ![5,2,1] = 702 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_2_1, s_5_3_1]
private theorem s_5_2_0 : count 7 14 ![5,2,0] = 2860 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_6_2_0, s_5_3_0, s_5_2_1]
private theorem s_5_1_0 : count 7 15 ![5,1,0] = 3850 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_1_0, s_5_2_0]
private theorem s_5_0_0 : count 7 16 ![5,0,0] = 4972 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_6_0_0, s_5_1_0]
private theorem s_4_3_2 : count 7 12 ![4,3,2] = 110 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_2]
private theorem s_4_3_1 : count 7 13 ![4,3,1] = 572 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_1, s_4_3_2]
private theorem s_4_3_0 : count 7 14 ![4,3,0] = 1872 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_3_0, s_4_3_1]
private theorem s_4_2_1 : count 7 14 ![4,2,1] = 1274 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_2_1, s_4_3_1]
private theorem s_4_2_0 : count 7 15 ![4,2,0] = 6006 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, s_5_2_0, s_4_3_0, s_4_2_1]
private theorem s_4_1_0 : count 7 16 ![4,1,0] = 9856 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_1_0, s_4_2_0]
private theorem s_4_0_0 : count 7 17 ![4,0,0] = 14828 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_5_0_0, s_4_1_0]
private theorem s_3_2_1 : count 7 15 ![3,2,1] = 1274 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_1]
private theorem s_3_2_0 : count 7 16 ![3,2,0] = 7280 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_2_0, s_3_2_1]
private theorem s_3_1_0 : count 7 17 ![3,1,0] = 17136 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_1_0, s_3_2_0]
private theorem s_3_0_0 : count 7 18 ![3,0,0] = 31964 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_4_0_0, s_3_1_0]
private theorem s_2_1_0 : count 7 18 ![2,1,0] = 17136 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_1_0]
private theorem s_2_0_0 : count 7 19 ![2,0,0] = 49100 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_3_0_0, s_2_1_0]
private theorem s_1_0_0 : count 7 20 ![1,0,0] = 49100 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_2_0_0]
private theorem s_0_0_0 : count 7 21 ![0,0,0] = 49100 := by rw [grid_step]; simp (disch := decide) only [Nat.reduceAdd, if_pos, if_neg, s_1_0_0]

theorem value : ThreeRows.count 7 = 49100 := by
  change tableaux 3 7 = _
  rw [sequence_eq_count, origin_grid]; exact s_0_0_0
end W7

#print axioms W7.value
end A181199.ThreeWidthTable
