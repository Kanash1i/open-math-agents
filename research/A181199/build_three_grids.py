from pathlib import Path
from functools import lru_cache
p=Path(__file__).resolve().parent
hdr='''import RectangularPrefixes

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
'''
lines=[hdr]
for n in range(1,8):
 lines.extend([f'namespace W{n}', ''])
 def name(v): return 's_'+'_'.join(map(str,v))
 @lru_cache(None)
 def solve(v):
  rem=3*n-sum(v); vs='!['+','.join(map(str,v))+']'
  if rem==0: val=1; proof=f'full_grid {n}'
  else:
   nxt=[v[:i]+(x+1,)+v[i+1:] for i,x in enumerate(v) if x<n and (i==0 or min(n,x+2)<=v[i-1])]
   val=sum(solve(x) for x in nxt)
   rules=['Nat.reduceAdd','if_pos']+([] if len(nxt)==3 else ['if_neg'])+[name(x) for x in nxt]
   proof='by rw [grid_step]; simp (disch := decide) only ['+', '.join(rules)+']'
  lines.append(f'private theorem {name(v)} : count {n} {rem} {vs} = {val} := {proof}')
  return val
 start=(0,0,0); val=solve(start)
 lines+=['',f'theorem value : ThreeRows.count {n} = {val} := by',f'  change tableaux 3 {n} = _',f'  rw [sequence_eq_count, origin_grid]; exact {name(start)}',f'end W{n}','']
lines+=['#print axioms W7.value','end A181199.ThreeWidthTable']
(p/'ThreeWidthTable.lean').write_text('\n'.join(lines)+'\n')
