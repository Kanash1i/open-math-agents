import SparseResidue
import FiveStep

/-! Exact enumeration of all five-position ternary templates, on the ten row phases.
For each row the five residue masses are checked against the binomial theorem data.
All finite arithmetic is reduced by the kernel. -/
namespace A399743.Periodic
open Finset

private structure Counts where
  z0 : ℤ
  z1 : ℤ
  z2 : ℤ
  z3 : ℤ
  z4 : ℤ
  fib : ℤ
deriving DecidableEq

private def mass (n : ℕ) (j : ZMod 5) : ℤ :=
  ∑ k ∈ range (n+1), if (k:ZMod 5)=j then (Nat.fast_choose n k : ℤ) else 0

private def counts (n : ℕ) : Counts :=
  ⟨mass n 0,mass n 1,mass n 2,mass n 3,mass n 4,Nat.fib n⟩

private def signValue (i : Fin 3) : ℤ := (i.val:ℤ)-1

private def Counts.score (s : Counts) (a b c d e : Fin 3) : ℤ :=
  s.z0*signValue a+s.z1*signValue b+s.z2*signValue c+s.z3*signValue d+s.z4*signValue e-s.fib

private theorem score_real (w : ZMod 5 → Fin 3) (n : ℕ) :
    ((counts n).score (w 0) (w 1) (w 2) (w 3) (w 4) : ℝ) =
      weightedRow (signedWeight w) n - Nat.fib n := by
  have regroup : (∑ j : ZMod 5, mass n j * signValue (w j)) =
      ∑ k ∈ range (n+1), (n.choose k:ℤ)*signValue (w (k:ZMod 5)) := by
    simp only [mass,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single (k:ZMod 5)]
    · simp [Nat.choose_eq_fast_choose]
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  change (∑ j : Fin 5, mass n j * signValue (w j)) = _ at regroup
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at regroup
  have h : (counts n).score (w 0) (w 1) (w 2) (w 3) (w 4) =
      (∑ k ∈ range (n+1), (n.choose k:ℤ)*signValue (w (k:ZMod 5))) - n.fib := by
    unfold Counts.score counts
    rw [←regroup]
    simp only [add_assoc]
    rfl
  rw [h]
  simp [weightedRow,signedWeight,signValue]

private def table : ℕ → Counts
  | 0 => ⟨1,0,0,0,0,0⟩
  | 1 => ⟨1,1,0,0,0,1⟩
  | 2 => ⟨1,2,1,0,0,1⟩
  | 3 => ⟨1,3,3,1,0,2⟩
  | 4 => ⟨1,4,6,4,1,3⟩
  | 5 => ⟨2,5,10,10,5,5⟩
  | 6 => ⟨7,7,15,20,15,8⟩
  | 7 => ⟨22,14,22,35,35,13⟩
  | 8 => ⟨57,36,36,57,70,21⟩
  | 9 => ⟨127,93,72,93,127,34⟩
  | 10 => ⟨254,220,165,165,220,55⟩
  | 11 => ⟨474,474,385,330,385,89⟩
  | 12 => ⟨859,948,859,715,715,144⟩
  | 13 => ⟨1574,1807,1807,1574,1430,233⟩
  | 14 => ⟨3004,3381,3614,3381,3004,377⟩
  | 15 => ⟨6008,6385,6995,6995,6385,610⟩
  | 16 => ⟨12393,12393,13380,13990,13380,987⟩
  | 17 => ⟨25773,24786,25773,27370,27370,1597⟩
  | 18 => ⟨53143,50559,50559,53143,54740,2584⟩
  | 19 => ⟨107883,103702,101118,103702,107883,4181⟩
  | 20 => ⟨215766,211585,204820,204820,211585,6765⟩
  | 21 => ⟨427351,427351,416405,409640,416405,10946⟩
  | 22 => ⟨843756,854702,843756,826045,826045,17711⟩
  | 23 => ⟨1669801,1698458,1698458,1669801,1652090,28657⟩
  | 24 => ⟨3321891,3368259,3396916,3368259,3321891,46368⟩
  | 25 => ⟨6643782,6690150,6765175,6765175,6690150,75025⟩
  | 26 => ⟨13333932,13333932,13455325,13530350,13455325,121393⟩
  | 27 => ⟨26789257,26667864,26789257,26985675,26985675,196418⟩
  | 28 => ⟨53774932,53457121,53457121,53774932,53971350,317811⟩
  | 29 => ⟨107746282,107232053,106914242,107232053,107746282,514229⟩
  | 30 => ⟨215492564,214978335,214146295,214146295,214978335,832040⟩
  | 31 => ⟨430470899,430470899,429124630,428292590,429124630,1346269⟩
  | 32 => ⟨859595529,860941798,859595529,857417220,857417220,2178309⟩
  | 33 => ⟨1717012749,1720537327,1720537327,1717012749,1714834440,3524578⟩
  | 34 => ⟨3431847189,3437550076,3441074654,3437550076,3431847189,5702887⟩
  | 35 => ⟨6863694378,6869397265,6878624730,6878624730,6869397265,9227465⟩
  | 36 => ⟨13733091643,13733091643,13748021995,13757249460,13748021995,14930352⟩
  | 37 => ⟨27481113638,27466183286,27481113638,27505271455,27505271455,24157817⟩
  | 38 => ⟨54986385093,54947296924,54947296924,54986385093,55010542910,39088169⟩
  | 39 => ⟨109996928003,109933682017,109894593848,109933682017,109996928003,63245986⟩
  | 40 => ⟨219993856006,219930610020,219828275865,219828275865,219930610020,102334155⟩
  | _ => ⟨0,0,0,0,0,0⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem table_checked : ∀ n : Fin 41, counts n.val=table n.val := by decide +kernel

private def condition (r : ℕ) (x0 x1 x2 x3 : ℤ) : Prop :=
  (x0=0 ∧ x1=0 ∧ x2=0) ∨ ((r≤5 ∨ x0≠0) ∧
   ((0<x1 ∧ x1≤x2 ∧ 0≤x3-123*x2+x1) ∨ (x1<0 ∧ x2≤x1 ∧ x3-123*x2+x1≤0)))

private instance (r : ℕ) (x0 x1 x2 x3 : ℤ) : Decidable (condition r x0 x1 x2 x3) := by
  unfold condition
  infer_instance

private theorem all_signs : ∀ (r : Fin 10) (a b c d e : Fin 3),
    let s := fun t : ℕ => (table (r.val+1+10*t)).score a b c d e
    condition (r.val+1) (s 0) (s 1) (s 2) (s 3) := by decide +kernel

/-- Initial conditions for the ten-step recurrence, for every ternary period-five word. -/
theorem five_signs_data (w : ZMod 5 → Fin 3) (r : ℕ) (hr : 1≤r) (hr' : r≤10) :
    let D := fun t : ℕ => fiveError (signedWeight w) (r+10*t)
    (D 0=0 ∧ D 1=0 ∧ D 2=0) ∨ ((r≤5 ∨ D 0≠0) ∧
      ((0<D 1 ∧ D 1≤D 2 ∧ 0≤D 3-123*D 2+D 1) ∨
       (D 1<0 ∧ D 2≤D 1 ∧ D 3-123*D 2+D 1≤0))) := by
  let idx : Fin 10 := ⟨r-1,by omega⟩
  have he : idx.val+1=r := by dsimp [idx]; omega
  have q := all_signs idx (w 0) (w 1) (w 2) (w 3) (w 4)
  change condition (idx.val+1) _ _ _ _ at q
  rw [he] at q
  let s := fun t : ℕ => (table (r+10*t)).score (w 0) (w 1) (w 2) (w 3) (w 4)
  have hcast (t : ℕ) (ht : t≤3) : (s t:ℝ)=
      weightedRow (signedWeight w) (r+10*t) - Nat.fib (r+10*t) := by
    have hbound : r+10*t<41 := by omega
    exact (congrArg (fun row : Counts => (row.score (w 0) (w 1) (w 2) (w 3) (w 4):ℝ))
      (table_checked ⟨_,hbound⟩).symm).trans (score_real w _)
  dsimp only [fiveError]
  rw [←hcast 0 (by decide),←hcast 1 (by decide),←hcast 2 (by decide),←hcast 3 (by decide)]
  change condition r (s 0) (s 1) (s 2) (s 3) at q
  unfold condition at q
  exact_mod_cast q

/-- The template equal to +1 at 4 modulo 5 and zero elsewhere. -/
def singletonFour (k : ZMod 5) : Fin 3 := if k=4 then 2 else 1

theorem singletonFour_exception :
    fiveError (signedWeight singletonFour) 5=0 ∧ fiveError (signedWeight singletonFour) 15=5775 := by
  unfold fiveError
  rw [←score_real,←score_real,
    table_checked ⟨5,by decide⟩,table_checked ⟨15,by decide⟩]
  have q : (table 5).score (singletonFour 0) (singletonFour 1) (singletonFour 2) (singletonFour 3) (singletonFour 4)=0 ∧
      (table 15).score (singletonFour 0) (singletonFour 1) (singletonFour 2) (singletonFour 3) (singletonFour 4)=5775 := by decide +kernel
  exact_mod_cast q

#print axioms five_signs_data
#print axioms singletonFour_exception
end A399743.Periodic
