import Mathlib

/-!
Apache-2.0. Left to Solve R1 for A399743, by @connoranderson, PR #36770.
Source: https://github.com/lefttosolve2/open-math-agents/blob/6c078d7cc47f184ffe28561a4ca1ae11db0b9580/reductions/oeis-a399743.R1.lean
Git blob: 755d1751dda2629048921f34c23cbe6b56d1ca9e.
The original problem-statement import was replaced by Mathlib. Original lines
2–177, 359–1454 and 1891–1903 are retained verbatim. The other declarations are
not needed for the two exchange theorems. See LICENSE and NOTICE in this directory.
-/

/-!
# Signed representations of Fibonacci numbers in a row of Pascal's triangle

The modulus-five representation of Dresden and Li has exactly ceil(2n/5)
entries. For every fixed period, each matching signed pattern on any sufficiently large
row uses at least floor((2*n+4)/5) slots. The modulus-five pattern attains
that count exactly. The chosen pattern may vary between rows.
The proof uses the positive semidefinite centered Pascal operator on a finite cycle.
The minimum number of occupied positions is unbounded as n varies.

All rows from 0 to 146 satisfy Huber's bound by explicit certificates.
The remaining hypotheses are exact integer-relation problems on even half-rows.
H1 changes the even reference vector by a zero-weight vector. H2 changes the
odd reference vector by a vector whose adjacent sums have zero even-row weight.
The inverse implication proves necessity. An exact order-independent search
with gcd and magnitude pruning is also certified.

Sources: https://oeis.org/A399743 and
https://cs.uwaterloo.ca/journals/JIS/VOL26/Dresden/dresden26.html
-/
namespace Fib743

open Finset

theorem fold_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (n+1), f i =
      ∑ k ∈ range (n/2+1), (f k + if 2*k=n then 0 else f (n-k)) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp
  | one => simp [sum_range_succ]
  | more n ih _ =>
    have hdiv : (n+2)/2 = n/2+1 := by omega
    rw [hdiv, sum_range_succ f (n+2), sum_range_succ' f (n+1),
      sum_range_succ' (fun k => f k + if 2*k=n+2 then 0 else f (n+2-k)) (n/2+1),
      ih (fun k => f (k+1))]
    simp only [Nat.mul_zero, Nat.zero_ne_add_one, ↓reduceIte, Nat.sub_zero]
    have eq : (∑ k ∈ range (n/2+1), (f (k+1) + if 2*k=n then 0 else f (n-k+1))) =
        ∑ k ∈ range (n/2+1), (f (k+1) + if 2*(k+1)=n+2 then 0 else f (n+2-(k+1))) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      simp only [show 2*(k+1)=n+2 ↔ 2*k=n by omega, show n+2-(k+1) = n-k+1 by omega]
    rw [eq]
    ac_rfl

private theorem full_sets {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℤ)
    (T : ℤ) (B : ℕ) :
    (∃ g : I → ℤ, (∀ i, (g i).natAbs ≤ 1) ∧ (∑ i, g i*c i)=T ∧
      (∑ i, (g i).natAbs) ≤ B) ↔
    ∃ p m : Finset I, Disjoint p m ∧ (∑ i ∈ p, c i)-(∑ i ∈ m, c i)=T ∧ p.card+m.card≤B := by
  classical
  constructor
  · rintro ⟨g,hg,ht,hb⟩
    let p := univ.filter (fun i => g i=1)
    let m := univ.filter (fun i => g i= -1)
    refine ⟨p,m,disjoint_left.mpr (fun i hi hm => ?_), ?_, ?_⟩
    · simp [p,m] at hi hm
      omega
    · rw [← ht]
      simp only [p,m,sum_filter,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h := hg i
      have : g i = -1 ∨ g i=0 ∨ g i=1 := by omega
      rcases this with h'|h'|h' <;> simp [h']
    · refine le_trans ?_ hb
      simp only [p,m,card_eq_sum_ones,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have h := hg i
      have : g i = -1 ∨ g i=0 ∨ g i=1 := by omega
      rcases this with h'|h'|h' <;> simp [h']
  · rintro ⟨p,m,hd,ht,hb⟩
    let g := fun i => if i ∈ p then (1:ℤ) else if i ∈ m then -1 else 0
    have hdis := disjoint_left.mp hd
    refine ⟨g, fun i => ?_, ?_, ?_⟩
    · by_cases h : i ∈ p
      · simp [g,h]
      · by_cases h' : i ∈ m <;> simp [g,h,h']
    · rw [← ht, ← univ_inter p, ← univ_inter m, ← filter_mem_eq_inter, ← filter_mem_eq_inter]
      simp only [sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hp : i∈p
      · simp [g,hp,hdis hp]
      · by_cases hm : i∈m <;> simp [g,hp,hm]
    · refine le_trans ?_ hb
      rw [← univ_inter p, ← univ_inter m, ← filter_mem_eq_inter, ← filter_mem_eq_inter]
      simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hp : i∈p
      · simp [g,hp,hdis hp]
      · by_cases hm : i∈m <;> simp [g,hp,hm]

private theorem full_nat_sets (n : ℕ) (T : ℤ) (B : ℕ) :
    (∃ g : ℕ → ℤ, (∀ i ≤ n, (g i).natAbs ≤ 1) ∧
      (∑ i ∈ range (n+1), g i*(n.choose i:ℤ))=T ∧ (∑ i ∈ range (n+1), (g i).natAbs) ≤ B) ↔
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val:ℤ))-(∑ i ∈ m, (n.choose i.val:ℤ))=T ∧ p.card+m.card≤B := by
  rw [← full_sets]
  constructor
  · rintro ⟨g,hg,ht,hb⟩
    exact ⟨fun i => g i.val, fun i => hg _ (by omega),
      (Fin.sum_univ_eq_sum_range _ _).trans ht, (Fin.sum_univ_eq_sum_range _ _).trans_le hb⟩
  · rintro ⟨g,hg,ht,hb⟩
    let gn := fun i => if h:i<n+1 then g ⟨i,h⟩ else 0
    refine ⟨gn,fun i hi => ?_, ?_, ?_⟩
    · simpa only [gn, dif_pos (show i<n+1 by omega)] using hg ⟨i,by omega⟩
    · rw [← Fin.sum_univ_eq_sum_range]
      simpa only [gn, dif_pos (Fin.isLt _), Fin.eta] using ht
    · rw [← Fin.sum_univ_eq_sum_range]
      simpa only [gn, dif_pos (Fin.isLt _), Fin.eta] using hb

theorem folded_iff (n : ℕ) (T : ℤ) (B : ℕ) :
    (∃ w : ℕ → ℤ, (∀ k ≤ n/2, (w k).natAbs ≤ if 2*k=n then 1 else 2) ∧
      (∑ k ∈ range (n/2+1), w k*(n.choose k:ℤ)) = T ∧
      (∑ k ∈ range (n/2+1), (w k).natAbs) ≤ B) ↔
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val:ℤ))-(∑ i ∈ m, (n.choose i.val:ℤ))=T ∧ p.card+m.card≤B := by
  rw [← full_nat_sets]
  constructor
  · rintro ⟨w,hw,ht,hb⟩
    let f (z : ℤ) := if z< -1 then (-1:ℤ) else if 1<z then 1 else z
    let g (i : ℕ) := if i≤n/2 then f (w i) else w (n-i) - f (w (n-i))
    have vals (k : ℕ) (hk : k ≤ n/2) :
        w k = -2 ∨ w k = -1 ∨ w k = 0 ∨ w k = 1 ∨ w k = 2 := by
      have hk' := hw k hk
      split at hk' <;> omega
    have piece (k : ℕ) (hk : k≤n/2) :
        (g k + if 2*k=n then 0 else g (n-k)) = w k ∧
        ((g k).natAbs + if 2*k=n then 0 else (g (n-k)).natAbs) = (w k).natAbs := by
      by_cases hc : 2*k=n
      · have h1 := hw k hk
        rw [if_pos hc] at h1
        have hw1 : w k = -1 ∨ w k=0 ∨ w k=1 := by omega
        rcases hw1 with h|h|h <;> simp [g,hk,hc,h,f]
      · have hmirror : ¬ n-k≤n/2 := by omega
        have hinv : n-(n-k)=k := by omega
        rcases vals k hk with h|h|h|h|h <;> simp [g,hk,hc,hmirror,hinv,h,f]
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      by_cases h : i≤n/2
      · rcases vals i h with h'|h'|h'|h'|h' <;> simp [g,h,h',f]
      · rcases vals (n-i) (by omega) with h'|h'|h'|h'|h' <;> simp [g,h,h',f]
    · rw [fold_range, ← ht]
      apply sum_congr rfl
      intro k hk
      have hl := mem_range.mp hk
      have h := (piece k (by omega)).1
      by_cases hc : 2*k=n
      · simpa [hc] using congrArg (fun z : ℤ => z*(n.choose k:ℤ)) h
      · simpa [hc,add_mul,Nat.choose_symm (show k≤n by omega)] using
            congrArg (fun z : ℤ => z*(n.choose k:ℤ)) h
    · rw [fold_range]
      apply le_trans (le_of_eq ?_) hb
      exact sum_congr rfl fun k hk => (piece k (Nat.le_of_lt_succ (mem_range.mp hk))).2
  · rintro ⟨g,hg,ht,hb⟩
    let w (k : ℕ) := g k + if 2*k=n then 0 else g (n-k)
    refine ⟨w,?_,?_,?_⟩
    · intro k hk
      have hk0 := hg k (by omega)
      have hk1 := hg (n-k) (by omega)
      by_cases hc : 2*k=n
      · simpa [w,hc] using hk0
      · simp only [w, if_neg hc]
        exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [← ht,fold_range n]
      apply sum_congr rfl
      intro k hk
      have hl := mem_range.mp hk
      by_cases hc : 2*k=n <;> simp [w,hc,add_mul,Nat.choose_symm (show k≤n by omega)]
    · rw [fold_range] at hb
      refine le_trans (sum_le_sum (fun k hk => ?_)) hb
      by_cases hc : 2*k=n
      · simp [w,hc]
      · simpa [w,hc] using Int.natAbs_add_le (g k) (g (n-k))

end Fib743
namespace Fib743
open Finset Filter Topology Matrix

/-- A finite sum of nonnegative real exponentials that vanishes at arbitrarily
large integer times vanishes at every positive integer time. -/
theorem positive_moments (S : Finset ℝ) (c : ℝ → ℝ) (hp : ∀ x ∈ S, 0 ≤ x)
    (hz : ∃ᶠ n : ℕ in atTop, ∑ x ∈ S, c x*x^n = 0) :
    ∀ m : ℕ, 0 < m → ∑ x ∈ S, c x*x^m = 0 := by
  classical
  let T := S.filter fun x => 0<x ∧ c x ≠ 0
  have eqT (n : ℕ) (hn : 0<n) :
      ∑ x ∈ T, c x*x^n = ∑ x ∈ S, c x*x^n := by
    apply sum_subset_zero_on_sdiff (filter_subset ..)
    · intro x hout
      obtain ⟨hS,hx⟩ := mem_sdiff.mp hout
      have : ¬ (0<x ∧ c x ≠ 0) := by simpa [T,hS] using hx
      by_cases hc : c x=0
      · simp [hc]
      · have ha := hp x hS
        have e : x=0 := by by_contra h; exact this ⟨lt_of_le_of_ne ha (Ne.symm h),hc⟩
        simp [e,hn.ne']
    · intro x hx
      rfl
  have empty : T = ∅ := by
    by_contra h
    let M := T.max' (Finset.nonempty_iff_ne_empty.mpr h)
    have mem : M ∈ T := Finset.max'_mem _ _
    have mm := Finset.mem_filter.mp mem
    have hM : 0<M := mm.2.1
    have tend : Tendsto (fun n : ℕ => ∑ x ∈ T, c x*(x/M)^n) atTop (𝓝 (c M)) := by
      have each (x : ℝ) (hx : x ∈ T) :
          Tendsto (fun n : ℕ => c x*(x/M)^n) atTop (𝓝 (if x=M then c M else 0)) := by
        by_cases e : x=M
        · subst x
          simp [hM.ne']
        · have hlt : x<M := lt_of_le_of_ne (Finset.le_max' T x hx) e
          have xp := (Finset.mem_filter.mp hx).2.1
          simpa only [if_neg e, mul_zero] using
            (tendsto_const_nhds (x := c x)).mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg xp.le hM.le)
                ((div_lt_one hM).mpr hlt))
      simpa [mem] using tendsto_finsetSum T each
    have zero : ∃ᶠ n : ℕ in atTop, (∑ x ∈ T, c x*(x/M)^n)=0 := by
      refine (hz.and_eventually (eventually_gt_atTop 0)).mono ?_
      rintro n ⟨e,hn⟩
      simp_rw [div_pow,mul_div_assoc']
      rw [← Finset.sum_div, eqT n hn, e,zero_div]
    exact mm.2.2 (tendsto_nhds_unique_of_frequently_eq tend tendsto_const_nhds zero)
  intro m hm
  rw [← eqT m hm, empty, Finset.sum_empty]

theorem psd_moments {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : B.PosSemidef) (v : ι → ℝ) (i : ι)
    (hz : ∃ᶠ n : ℕ in atTop, ((B^n).mulVec v) i = 0) :
    ∀ m : ℕ, 0 < m → ((B^m).mulVec v) i = 0 := by
  classical
  let a := hB.1.eigenvalues
  let U := hB.1.eigenvectorUnitary
  let w := (star U : Matrix ι ι ℝ).mulVec v
  let c := fun j : ι => (U : Matrix ι ι ℝ) i j * w j
  have expn (n : ℕ) : ((B^n).mulVec v) i = ∑ j, c j*(a j)^n := by
    have rep : B^n = ((U : Matrix ι ι ℝ) * diagonal (a^n)) * (star U : Matrix ι ι ℝ) := by
      conv_lhs => rw [hB.1.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
        Unitary.conjStarAlgAut_apply]
      rfl
    rw [rep, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (∑ j, (U : Matrix ι ι ℝ) i j * (diagonal (a^n) *ᵥ w) j) = _
    simp only [Matrix.mulVec_diagonal, Pi.pow_apply, c]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let S := univ.image a
  let C := fun x : ℝ => ∑ j ∈ univ.filter (fun j : ι => a j=x), c j
  have grouped (n : ℕ) : (B^n *ᵥ v) i = ∑ x ∈ S, C x*x^n := by
    rw [expn]
    refine (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem a (mem_univ j))
      (fun j => c j * (a j)^n)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro x hx
    rw [show C x*x^n=∑ j ∈ univ.filter (fun j : ι => a j=x), c j*x^n by
      unfold C; rw [Finset.sum_mul]]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  have nonneg : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hB.eigenvalues_nonneg j
  simp_rw [grouped] at hz ⊢
  exact positive_moments S C nonneg hz

private theorem periodic_aux (ι : Type*) [Finite ι] :
  (∀ n : ℕ,
    let p := (univ : Finset (Fin (n+1))).filter fun k => k.val%5=(n/2 + if n%2=0 then 1 else 0)%5
    let m := (univ : Finset (Fin (n+1))).filter fun k => k.val%5=(n/2+2)%5
    Disjoint p m ∧ (∑ k ∈ p, (n.choose k.val:ℤ)) - (∑ k ∈ m, (n.choose k.val:ℤ)) =
      (Nat.fib n:ℤ) ∧ p.card+m.card=(2*n+4)/5) ∧
  (∀ (q : ℕ), 0 < q → ∀ (c : ι → ℤ → ℝ), (∀ i, Function.Periodic (c i) ((10*q:ℕ):ℤ)) →
    ∀ᶠ j : ℕ in atTop, ∀ i : ι,
      (∑ k ∈ range (2*(10*q*j)+1), ((2*(10*q*j)).choose k:ℝ)*c i k) =
        (Nat.fib (2*(10*q*j)):ℝ) → 4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k|) ∧
  (∀ (q : ℕ), 0<q → ∀ (c : ℤ→ℝ),
    Function.Periodic c ((10*q:ℕ):ℤ) →
    (∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1),
      ((2*m).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m):ℝ)) →
    4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k|) ∧
  (∀ (q : ℕ), 0<q → ∀ (c : ℤ→ℝ),
    Function.Periodic c ((10*q:ℕ):ℤ) →
    (∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1+1),
      ((2*m+1).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m+1):ℝ)) →
    4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k|) ∧
  (∀ (p : ℕ) [NeZero p],
    ∀ᶠ n : ℕ in atTop, ∀ pat : ZMod p → Fin 3,
      let w := fun k : ℕ => ((pat (k:ZMod p)).val:ℤ)-1
      (∑ k ∈ range (n+1), (n.choose k:ℤ)*w k) = (Nat.fib n:ℤ) →
        (2*n+4)/5 ≤ ((range (n+1)).filter fun k => w k≠0).card) := by

  let walk (x : ℤ → ℝ) (k : ℤ) := x (k-1) + 2*x k + x (k+1)

  have walk_eq (x : ℤ → ℝ) (k : ℤ) : walk x k = x (k-1)+2*x k+x (k+1) := rfl

  let foldAt (x : ℤ → ℝ) (k : ℤ) := x k + x (-k)

  have walk_fold (x : ℤ → ℝ) (k : ℤ) :
      foldAt (walk x) k = foldAt x (k-1) + 2*foldAt x k + foldAt x (k+1) := by
    simp only [foldAt,walk_eq,neg_sub,neg_add_rev]
    rw [show (1:ℤ)-k = -k+1 by ring,show -(1:ℤ) + -k = -k-1 by ring]
    ring

  have folded_vanish {x : ℤ → ℝ} (h : ∀ m : ℕ, (walk^[m] x) 0 = 0) :
      ∀ k m : ℕ, foldAt (walk^[m] x) k = 0 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      intro m
      simp [foldAt, h m]
    | one =>
      intro m
      have h1 := h (m+1)
      rw [Function.iterate_succ_apply'] at h1
      simp only [walk_eq,zero_sub,zero_add,h m,mul_zero,add_zero] at h1
      simpa only [foldAt,Nat.cast_one,add_comm] using h1
    | more k hk hk1 =>
      intro m
      have h2 := hk1 (m+1)
      rw [Function.iterate_succ_apply',walk_fold] at h2
      push_cast at h2 ⊢
      rw [add_sub_cancel_right, hk, show (k:ℤ)+1=((k+1:ℕ):ℤ) by simp,hk1] at h2
      simpa only [zero_add,mul_zero,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℤ)+1=2 by decide] using h2


  have folded_of_positive_moments {x : ℤ → ℝ}
      (h : ∀ m : ℕ, (walk^[m+1] x) 0 = 0) (k : ℕ) :
      x k + x (-(k:ℤ)) = (-1:ℝ)^k * (2*x 0) := by
    have h' : ∀ m : ℕ, (walk^[m] (walk x)) 0 = 0 := by
      intro m
      simpa only [Function.iterate_succ_apply] using h m
    have eq (j : ℕ) := folded_vanish h' j 0
    change foldAt x k = _
    induction k using Nat.twoStepInduction with
    | zero => simp [foldAt]; ring
    | one =>
      have h0 := h 0
      simp [walk_eq] at h0
      simp [foldAt]
      linarith
    | more k hk hk1 =>
      have hrec := eq (k+1)
      simp only [Function.iterate_zero, id_eq,walk_fold,Nat.cast_add,Nat.cast_one,
        add_sub_cancel_right] at hrec
      change foldAt x k + 2*foldAt x ((k+1:ℕ):ℤ) + foldAt x ((k+2:ℕ):ℤ) = 0 at hrec
      rw [hk,hk1] at hrec
      rw [pow_succ] at hrec
      rw [pow_succ,pow_succ]
      linarith

  let fiveFilter (k : ℤ) : ℝ := if k % 5 = 1 then 1 else if k % 5 = 2 then -1 else 0

  let row (n : ℕ) (r : ℤ) : ℤ :=
    ∑ k ∈ range (n+1), (n.choose k : ℤ)*(if ((k:ℤ)-r)%5=0 then 1 else 0)

  have period {n : ℕ} {r s : ℤ} (e : r%5=s%5) : row n r = row n s := by
    unfold row
    apply Finset.sum_congr rfl
    intro k hk
    simp only [show ((k:ℤ)-r)%5=0 ↔ ((k:ℤ)-s)%5=0 by omega]

  have reflect (n : ℕ) (r : ℤ) : row n r = row n (n-r) := by
    unfold row
    rw [← Finset.sum_range_reflect (fun k => (n.choose k:ℤ)*(if ((k:ℤ)-r)%5=0 then 1 else 0))]
    apply Finset.sum_congr rfl
    intro k hk
    have h : k≤n := by simpa using hk
    simp only [Nat.add_sub_cancel, Nat.choose_symm h, Nat.cast_sub h]
    simp only [show ((n:ℤ)-k-r)%5=0 ↔ ((k:ℤ)-(n-r))%5=0 by omega]

  have next (n : ℕ) (r : ℤ) : row (n+1) r = row n r + row n (r-1) := by
    unfold row
    rw [Finset.sum_choose_succ_mul (fun i _ => if ((i:ℤ)-r)%5=0 then (1:ℤ) else 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_add,Nat.cast_one,show (k:ℤ)+1-r = k-(r-1) by ring]

  have two_steps (n : ℕ) (r : ℤ) :
      row (n+2) (r+1) = row n (r+1) + 2*row n r + row n (r-1) := by
    rw [next,add_sub_cancel_right,next,next]
    rw [add_sub_cancel_right]
    ring

  have reference_even_rows (m : ℕ) :
      row (2*m) (m+1) - row (2*m) (m+2) = (Nat.fib (2*m) : ℤ) ∧
      row (2*m) m - row (2*m) (m+2) = (Nat.fib (2*m+1) : ℤ) := by
    induction m with
    | zero => decide
    | succ m ih =>
      have s₁ : row (2*m) ((m:ℤ)-1) = row (2*m) (m+1) := by
        rw [reflect (2*m) ((m:ℤ)-1)]
        apply period
        push_cast
        omega
      have s₃ : row (2*m) ((m:ℤ)+2+1) = row (2*m) (m+2) := by
        rw [reflect (2*m) ((m:ℤ)+2+1)]
        apply period
        push_cast
        omega
      rw [show 2*(m+1)=2*m+2 by omega]
      push_cast
      rw [show (m:ℤ)+1+2=(m+2)+1 by ring,two_steps,two_steps,two_steps]
      rw [show (m:ℤ)+1-1=m by ring,show (m:ℤ)+2-1=m+1 by ring,
        show (m:ℤ)+2=m+1+1 by ring] at *
      rw [s₁,s₃]
      rw [Nat.fib_add_two (n := 2*m+1), Nat.fib_add_two (n := 2*m)]
      push_cast
      constructor <;> linarith

  have odd_row (m : ℕ) :
      row (2*m+1) m - row (2*m+1) (m+2) = (Nat.fib (2*m+1) : ℤ) := by
    have s : row (2*m) ((m:ℤ)-1) = row (2*m) (m+1) := by
      rw [reflect (2*m) ((m:ℤ)-1)]
      apply period
      push_cast
      omega
    rw [next,next,s,show (m:ℤ)+2-1=m+1 by ring]
    linarith only [(reference_even_rows m).2]

  let positions (n r : ℕ) : Finset (Fin (n+1)) :=
    univ.filter fun k => k.val%5=r%5

  let posRef (n : ℕ) := positions n (n/2 + if n%2=0 then 1 else 0)
  let negRef (n : ℕ) := positions n (n/2+2)

  have row_positions (n r : ℕ) :
      (∑ k ∈ positions n r, (n.choose k.val : ℤ)) = row n r := by
    unfold positions
    rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k =>
      if k%5=r%5 then (n.choose k:ℤ) else 0)]
    unfold row
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k%5=r%5
    · simp [h,show ((k:ℤ)-r)%5=0 by omega]
    · simp [h,show ((k:ℤ)-r)%5≠0 by omega]

  have count_aux (n r : ℕ) (hr : r<5) :
      (∑ k ∈ range n, if k%5=r then (1:ℕ) else 0) = (n+4-r)/5 := by
    induction n with
    | zero => simp; omega
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      split <;> omega

  have positions_card (n r : ℕ) :
      (positions n r).card = (n+5-r%5)/5 := by
    unfold positions
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_eq_sum_range (fun k =>
      if k%5=r%5 then (1:ℕ) else 0)]
    exact count_aux (n+1) _ (Nat.mod_lt _ (by decide))

  have reference (n : ℕ) :
      Disjoint (posRef n) (negRef n) ∧
      (∑ k ∈ posRef n, (n.choose k.val:ℤ)) -
        (∑ k ∈ negRef n, (n.choose k.val:ℤ)) = (Nat.fib n:ℤ) ∧
      (posRef n).card + (negRef n).card = (2*n+4)/5 := by
    unfold posRef negRef
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro k hp hn
      simp only [positions,mem_filter,mem_univ,true_and] at hp hn
      split at hp <;> omega
    · rw [row_positions,row_positions]
      obtain ⟨m, h | h⟩ : ∃ m : ℕ, n=2*m ∨ n=2*m+1 := ⟨n/2, by omega⟩
      · subst n
        simpa using (reference_even_rows m).1
      · subst n
        simpa [show (2*m+1)/2=m by omega] using odd_row m
    · rw [positions_card,positions_card]
      obtain ⟨q,t,ht,rfl⟩ : ∃ q t : ℕ, t<10 ∧ n=q*10+t :=
        ⟨n/10,n%10,Nat.mod_lt _ (by decide),by omega⟩
      interval_cases t <;> split <;> omega

  let cyclicIncidence (L : ℕ) [NeZero L] : Matrix (ZMod L) (ZMod L) ℝ :=
    Matrix.of (fun i j => (if j=i then 1 else 0) + if j=i+1 then 1 else 0)

  let cycleMatrix (L : ℕ) [NeZero L] : Matrix (ZMod L) (ZMod L) ℝ :=
    (cyclicIncidence L).transpose * cyclicIncidence L

  have cycleMatrix_psd (L : ℕ) [NeZero L] : (cycleMatrix L).PosSemidef := by
    simpa [cycleMatrix] using Matrix.posSemidef_conjTranspose_mul_self (cyclicIncidence L)

  have incidence_act (L : ℕ) [NeZero L] (v : ZMod L → ℝ) (i : ZMod L) :
      (cyclicIncidence L).mulVec v i = v i + v (i+1) := by
    simp [Matrix.mulVec, dotProduct, cyclicIncidence, add_mul, ite_mul, sum_add_distrib]

  have incidence_transpose_act (L : ℕ) [NeZero L] (v : ZMod L → ℝ) (i : ZMod L) :
      (cyclicIncidence L).transpose.mulVec v i = v i + v (i-1) := by
    have he (j : ZMod L) : i = j+1 ↔ j = i-1 := by
      rw [eq_sub_iff_add_eq,eq_comm]
    simp [Matrix.mulVec, dotProduct, cyclicIncidence, he, add_mul, ite_mul, sum_add_distrib]

  have cycleMatrix_act (L : ℕ) [NeZero L] (v : ZMod L → ℝ) (i : ZMod L) :
      (cycleMatrix L).mulVec v i = v (i-1)+2*v i+v (i+1) := by
    unfold cycleMatrix
    rw [← Matrix.mulVec_mulVec, incidence_transpose_act,
      incidence_act, incidence_act, sub_add_cancel]
    ring

  have cycle_walk (L : ℕ) [NeZero L] (m : ℕ) (v : ZMod L → ℝ) (k : ℤ) :
      (cycleMatrix L ^ m).mulVec v (k : ZMod L) =
        (walk^[m] (fun z : ℤ => v (z : ZMod L))) k := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, cycleMatrix_act,
        Function.iterate_succ_apply', walk_eq, ← ih (k-1), ← ih k, ← ih (k+1)]
      push_cast
      rfl

  have pascal_shift (n : ℕ) (f : ℕ → ℝ) :
      (∑ j ∈ range (n+1+1), ((n+1).choose j : ℝ)*f j) =
        (∑ j ∈ range (n+1), (n.choose j : ℝ)*f j) +
        ∑ j ∈ range (n+1), (n.choose j : ℝ)*f (j+1) := by
    have h : (∑ j ∈ range (n+1), (n.choose (j+1) : ℝ)*f (j+1))+f 0 =
        ∑ j ∈ range (n+1), (n.choose j : ℝ)*f j := by
      have a := sum_range_succ' (fun j => (n.choose j : ℝ)*f j) (n+1)
      have b := sum_range_succ (fun j => (n.choose j : ℝ)*f j) (n+1)
      simpa [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] using a.symm.trans b
    rw [sum_range_succ' (fun j => ((n+1).choose j : ℝ)*f j) (n+1)]
    simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,
      Nat.choose_zero_right,Nat.cast_one,one_mul]
    linarith

  have walk_binomial (m : ℕ) (x : ℤ → ℝ) (k : ℤ) :
      (walk^[m] x) k =
        ∑ j ∈ range (2*m+1), ((2*m).choose j : ℝ)*x (k+(j:ℤ)-m) := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', walk_eq, ih (k-1), ih k, ih (k+1)]
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      rw [pascal_shift, pascal_shift, pascal_shift]
      push_cast
      simp only [show ∀ j : ℕ, k+(j:ℤ)-((m:ℤ)+1) = k-1+j-m by intro j; ring,
        show ∀ j : ℕ, k+((j:ℤ)+1)-((m:ℤ)+1) = k+j-m by intro j; ring,
        show ∀ j : ℕ, k+((j:ℤ)+1+1)-((m:ℤ)+1) = k+1+j-m by intro j; ring]
      ring

  have five_binomial (m : ℕ) :
      (∑ j ∈ Finset.range (2*m+1), ((2*m).choose j : ℝ)*fiveFilter ((j:ℤ)-m)) =
      (Nat.fib (2*m) : ℝ) := by
    calc
      _ = ((row (2*m) ((m:ℤ)+1) - row (2*m) ((m:ℤ)+2) : ℤ) : ℝ) := by
        simp only [row, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have h1 : ((j:ℤ)-(m+1))%5=0 ↔ ((j:ℤ)-m)%5=1 := by omega
        have h2 : ((j:ℤ)-(m+2))%5=0 ↔ ((j:ℤ)-m)%5=2 := by omega
        by_cases c : ((j:ℤ)-m)%5=1
        · simp [fiveFilter,c,h1,h2]
        · by_cases d : ((j:ℤ)-m)%5=2 <;> simp [fiveFilter,c,d,h1,h2]
      _ = _ := by exact_mod_cast (reference_even_rows m).1

  have five_moment (m : ℕ) :
      (walk^[m] fiveFilter) 0 = (Nat.fib (2*m) : ℝ) := by
    simpa [walk_binomial] using five_binomial m

  have five_add (k : ℤ) : fiveFilter (k+5) = fiveFilter k := by
    simp [fiveFilter]

  have block_mass (j : ℕ) :
      (∑ i ∈ range 5, 2*|fiveFilter (10*(j:ℤ)+i)+fiveFilter (-(10*(j:ℤ)+i))|) = 8 := by
    have hd : (5:ℤ) ∣ 10*(j:ℤ) := ⟨2*(j:ℤ),by ring⟩
    norm_num [Finset.sum_range_succ, fiveFilter, Int.add_emod, Int.mul_emod, Int.neg_emod, hd]

  have sum_cycle_neg (c : ℤ → ℝ) (L : ℕ) (hp : Function.Periodic c (L:ℤ)) :
      (∑ k ∈ range L, |c (-(k:ℤ))|) = ∑ k ∈ range L, |c k| := by
    have h : (∑ k ∈ range (L+1), |c (-(k:ℤ))|) = ∑ k ∈ range (L+1), |c k| := by
      rw [← Finset.sum_range_reflect (fun k : ℕ => |c (k:ℤ)|) (L+1)]
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ L := by simpa using hk
      rw [Nat.add_sub_cancel,Nat.cast_sub hk',← hp (-(k:ℤ))]
      ring_nf
    rw [sum_range_succ,sum_range_succ] at h
    have u := hp (-(L:ℤ))
    have v := hp 0
    simp only [neg_add_cancel,zero_add] at u v
    rw [← u, v] at h
    linarith


  have period_support (c : ℤ → ℝ) (q : ℕ)
      (hp : Function.Periodic c ((10*q:ℕ):ℤ))
      (h : ∀ m : ℕ, (walk^[m+1] (fun k => c k - fiveFilter k)) 0 = 0) :
      4*(q:ℝ) ≤ ∑ i ∈ range (10*q), |c i| := by
    let mass (k : ℕ) := |c k| + |c (-(k:ℤ))|
    have pair (k : ℕ) : 2*|fiveFilter k + fiveFilter (-(k:ℤ))| ≤ mass k + mass (k+5) := by
      have x := folded_of_positive_moments h k
      have y := folded_of_positive_moments h (k+5)
      push_cast at y
      rw [five_add, show -((k:ℤ)+5)=(-(k:ℤ)-5)+0 by ring] at y
      simp only [add_zero] at y
      rw [← five_add (-(k:ℤ)-5),sub_add_cancel,pow_add] at y
      norm_num at y
      have eq : (c k+c (-(k:ℤ))) + (c ((k:ℤ)+5) + c (-((k:ℤ)+5))) =
          2*(fiveFilter k + fiveFilter (-(k:ℤ))) := by
        rw [show -((k:ℤ)+5)= -(k:ℤ)-5 by ring]
        linarith
      calc
        _ = |(c k+c (-(k:ℤ))) + (c ((k:ℤ)+5) + c (-((k:ℤ)+5)))| := by rw [eq,abs_mul]; norm_num
        _ ≤ (|c k| + |c (-(k:ℤ))|) + (|c ((k:ℤ)+5)| + |c (-((k:ℤ)+5))|) :=
          (abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_add_le ..))
        _ = _ := by simp [mass]
    have blocks (j : ℕ) : 8*(j:ℝ) ≤ ∑ i ∈ range (10*j), mass i := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ,sum_range_add]
        have hs := sum_le_sum (s := range 5) (fun i _ => pair (10*j+i))
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,block_mass,sum_add_distrib] at hs
        have split : (∑ i ∈ range 10, mass (10*j+i)) =
            (∑ i ∈ range 5, mass (10*j+i)) + ∑ i ∈ range 5, mass (10*j+i+5) := by
          rw [show 10=5+5 by decide,sum_range_add]
          simp only [add_assoc,add_comm 5 _]
        rw [split]
        push_cast
        linarith
    have hsum := blocks q
    simp only [mass,sum_add_distrib,sum_cycle_neg c _ hp] at hsum
    linarith

  have periodic_moments (L : ℕ) (hL : 0 < L) (v : ℤ → ℝ)
      (per : Function.Periodic v (L : ℤ))
      (hz : ∃ᶠ n : ℕ in atTop, (walk^[n] v) 0 = 0) :
      ∀ m : ℕ, (walk^[m+1] v) 0 = 0 := by
    let : NeZero L := ⟨hL.ne'⟩
    let w : ZMod L → ℝ := fun x => v x.val
    have lift : (fun k : ℤ => w (k : ZMod L)) = v := by
      funext k
      dsimp only [w]
      rw [ZMod.val_intCast,Int.emod_def,mul_comm]
      exact per.sub_int_mul_eq _
    have moments (n : ℕ) : ((cycleMatrix L)^n).mulVec w 0 = (walk^[n] v) 0 := by
      simpa only [Int.cast_zero,lift] using cycle_walk L n w 0
    have h := psd_moments (cycleMatrix L) (cycleMatrix_psd L) w 0
      (hz.mono fun n hn => (moments n).trans hn)
    intro m
    rw [← moments]
    exact h _ (by omega)


  have agreement_moments (q : ℕ) (hq : 0<q) (c : ℤ → ℝ)
      (hc : Function.Periodic c ((10*q : ℕ):ℤ))
      (many : ∃ᶠ j : ℕ in atTop, (∑ k ∈ range (2*(10*q*j)+1),
        ((2*(10*q*j)).choose k:ℝ)*c k) = (Nat.fib (2*(10*q*j)):ℝ)) :
      ∀ m : ℕ, (walk^[m+1] (fun z => c z-fiveFilter z)) 0 = 0 := by
    let L := 10*q
    have hL : 0 < L := by dsimp [L]; omega
    have p5 : Function.Periodic fiveFilter (L:ℤ) := by
      intro z
      simp [fiveFilter, L, Int.add_emod, Int.mul_emod]
    apply periodic_moments L hL _ (fun z => by rw [hc z,p5 z])
    rw [frequently_atTop] at many ⊢
    intro K
    obtain ⟨j,hj,e⟩ := many K
    refine ⟨L*j,le_trans hj (Nat.le_mul_of_pos_left j hL),?_⟩
    have e' := five_moment (L*j)
    rw [walk_binomial] at e' ⊢
    simp only [zero_add, mul_sub, sum_sub_distrib]
    have centre (k : ℕ) : c ((k:ℤ)-(L*j:ℕ)) = c k := by
      rw [Nat.cast_mul,mul_comm (L:ℤ)]
      exact hc.sub_int_mul_eq _
    simp_rw [centre]
    rw [sub_eq_zero]
    exact e.trans (by simpa only [zero_add] using e'.symm)



  have adaptive_period_mass (q : ℕ) (hq : 0 < q)
      (c : ι → ℤ → ℝ) (per : ∀ i, Function.Periodic (c i) ((10*q:ℕ):ℤ)) :
      ∀ᶠ j : ℕ in atTop, ∀ i : ι,
        (∑ k ∈ range (2*(10*q*j)+1), ((2*(10*q*j)).choose k:ℝ)*c i k) =
          (Nat.fib (2*(10*q*j)):ℝ) → 4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k| := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases periodMass : 4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k|
    · exact Filter.Eventually.of_forall fun _ _ => periodMass
    · have no : ∀ᶠ j : ℕ in atTop, ¬ (∑ k ∈ range (2*(10*q*j)+1),
            ((2*(10*q*j)).choose k:ℝ)*c i k) = (Nat.fib (2*(10*q*j)):ℝ) := by
        by_contra h
        exact periodMass (period_support (c i) q (per i) (agreement_moments q hq _ (per i) h))
      exact no.mono fun _ h e => (h e).elim
  have even_center_fold (q : ℕ) (hq : 0<q) (c : ℤ→ℝ)
      (per : Function.Periodic c ((10*q:ℕ):ℤ))
      (many : ∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1),
        ((2*m).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m):ℝ)) :
      ∀ m : ℕ, (walk^[m+1] (fun z => c z-fiveFilter z)) 0=0 := by
    apply periodic_moments (10*q) (by omega)
    · intro z
      dsimp only
      rw [per z]
      simp [fiveFilter,Int.add_emod,Int.mul_emod]
    · apply many.mono
      intro m h
      rw [walk_binomial]
      simp only [zero_add,mul_sub,sum_sub_distrib,h,five_binomial,sub_self]

  have even_center_mass (q : ℕ) (hq : 0<q) (c : ℤ→ℝ)
      (per : Function.Periodic c ((10*q:ℕ):ℤ))
      (many : ∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1),
        ((2*m).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m):ℝ)) :
      4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k| := by
    exact period_support c q per (even_center_fold q hq c per many)

  let oddFilter (k : ℤ) : ℝ := if k%5=0 then 1 else if k%5=2 then -1 else 0

  have odd_ref (m : ℕ) :
      (∑ j ∈ range (2*m+1+1), ((2*m+1).choose j:ℝ)*oddFilter ((j:ℤ)-m)) =
        (Nat.fib (2*m+1):ℝ) := by
    have v := (reference (2*m+1)).2.1
    unfold posRef negRef at v
    rw [row_positions,row_positions] at v
    have v' : row (2*m+1) m - row (2*m+1) ((m:ℤ)+2) = (Nat.fib (2*m+1):ℤ) := by
      simpa [show (2*m+1)/2=m by omega] using v
    calc
      _ = ((row (2*m+1) m - row (2*m+1) ((m:ℤ)+2):ℤ):ℝ) := by
        simp only [row,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have h2 : ((j:ℤ)-(m+2))%5=0 ↔ ((j:ℤ)-m)%5=2 := by omega
        by_cases h : ((j:ℤ)-m)%5=0
        · simp only [oddFilter,h2,h,if_true]
          norm_num
        · by_cases t : ((j:ℤ)-m)%5=2 <;> (simp only [oddFilter,h2,h,t,if_false,if_true]; norm_num)
      _ = _ := by exact_mod_cast v'

  have odd_walk (m : ℕ) (g : ℤ→ℝ) :
      (walk^[m] (fun z => g z+g (z+1))) 0 =
        ∑ j ∈ range (2*m+1+1), ((2*m+1).choose j:ℝ)*g ((j:ℤ)-m) := by
    rw [walk_binomial,pascal_shift]
    simp only [zero_add,mul_add,sum_add_distrib,Nat.cast_add,Nat.cast_one]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show (j:ℤ)-m+1=j+1-m by ring]


  have odd_pairs (g : ℤ→ℝ) (q : ℕ) (hq : 0<q)
      (per : Function.Periodic g ((10*q:ℕ):ℤ))
      (h : ∀ m : ℕ, (walk^[m+1] (fun z => g z+g (z+1))) 0=0) :
      ∀ k : ℕ, g k+g (1-(k:ℤ))=0 := by
    let d (k : ℕ) := g k+g (1-(k:ℤ))
    let b := g 0+g 1
    have recurrence (k : ℕ) : d k+d (k+1)=(-1:ℝ)^k*(2*b) := by
      have e := folded_of_positive_moments h k
      dsimp [d,b]
      simp only [zero_add] at e ⊢
      rw [show 1-((k:ℤ)+1)= -(k:ℤ) by ring,show 1-(k:ℤ)= -(k:ℤ)+1 by ring]
      linarith only [e]
    have sol (k : ℕ) : d k=(-1:ℝ)^k*(1-2*(k:ℝ))*b := by
      induction k with
      | zero => simp [d,b]
      | succ k ih =>
        have e := recurrence k
        rw [pow_succ,Nat.cast_succ]
        linear_combination e - ih
    have endp : d (10*q)=b := by
      dsimp [d,b]
      have u := per 0
      have v := per.sub_eq (1:ℤ)
      simpa only [zero_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg₂ (·+·) u v
    have last := sol (10*q)
    rw [endp,pow_mul] at last
    norm_num at last
    have hpos : 0<(q:ℝ) := by exact_mod_cast hq
    have bz : b=0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with hi|hi
      · nlinarith [mul_neg_of_pos_of_neg hpos hi]
      · nlinarith [mul_pos hpos hi]
    intro k
    simpa [bz,d] using sol k

  have cycle_mass_shift (c : ℤ→ℝ) (L s : ℕ) (hp : Function.Periodic c (L:ℤ)) :
      ∑ k ∈ range L, |c ((k:ℤ)+s)| = ∑ k ∈ range L, |c k| := by
    induction s with
    | zero => simp
    | succ s ih =>
      have u := sum_range_succ' (fun k : ℕ => |c ((k:ℤ)+s)|) L
      have v := sum_range_succ (fun k : ℕ => |c ((k:ℤ)+s)|) L
      rw [add_comm (L:ℤ),hp] at v
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at u
      simp only [Nat.cast_succ,show ∀ k : ℕ, (k:ℤ)+(s+1)=k+1+s by intro k; ring]
      linarith only [u,v,ih]

  have mass_flip (c : ℤ→ℝ) (L : ℕ) (hp : Function.Periodic c (L:ℤ)) :
      ∑ k ∈ range L, |c (1-(k:ℤ))| = ∑ k ∈ range L, |c k| := by
    rw [← cycle_mass_shift c L 2 hp]
    norm_num only [Nat.cast_ofNat]
    rw [← sum_range_reflect (fun k : ℕ => |c ((k:ℤ)+2)|) L]
    apply sum_congr rfl
    intro k hk
    have hk' : k<L := mem_range.mp hk
    rw [Nat.cast_sub (show k≤L-1 by omega),Nat.cast_sub (show 1≤L by omega),Nat.cast_one,
      ← hp (1-(k:ℤ))]
    ring_nf

  have odd_ref_mass (q : ℕ) :
      ∑ k ∈ range (10*q), |oddFilter k+oddFilter (1-(k:ℤ))| = 8*(q:ℝ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,sum_range_add,ih]
      have b : ∑ i ∈ range 10, |oddFilter ((10*q+i:ℕ):ℤ)+oddFilter (1-((10*q+i:ℕ):ℤ))| = 8 := by
        have op (u v : ℤ) (e : u%5 = v%5) : oddFilter u=oddFilter v := by simp only [oddFilter,e]
        have op1 (i : ℕ) : oddFilter ((10*q+i:ℕ):ℤ)=oddFilter i := by
          apply op
          push_cast
          omega
        have op2 (i : ℕ) : oddFilter (1-((10*q+i:ℕ):ℤ))=oddFilter (1-(i:ℤ)) := by
          apply op
          push_cast
          omega
        simp_rw [op1,op2]
        norm_num [sum_range_succ,oddFilter]
      rw [b,Nat.cast_succ]
      ring

  have odd_center_fold (q : ℕ) (hq : 0<q) (c : ℤ→ℝ)
      (per : Function.Periodic c ((10*q:ℕ):ℤ))
      (many : ∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1+1),
        ((2*m+1).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m+1):ℝ)) :
      ∀ k : ℕ, c k+c (1-(k:ℤ))=oddFilter k+oddFilter (1-(k:ℤ)) := by
    let g := fun z => c z-oddFilter z
    have pg : Function.Periodic g ((10*q:ℕ):ℤ) := by
      intro z
      dsimp only [g]
      rw [per z]
      have x : (z+((10*q:ℕ):ℤ))%5=z%5 := by push_cast; omega
      simp only [oddFilter,x]
    have ps : Function.Periodic (fun z => g z+g (z+1)) ((10*q:ℕ):ℤ) := by
      intro z
      dsimp only
      rw [pg z,show z+(↑(10*q):ℤ)+1=(z+1)+(↑(10*q):ℤ) by ring,pg]
    have wh := periodic_moments (10*q) (by omega) _ ps (many.mono fun m h => by
      rw [odd_walk]
      simp only [g,mul_sub,sum_sub_distrib,h,odd_ref,sub_self])
    have pairs := odd_pairs g q hq pg wh
    intro k
    have e := pairs k
    dsimp [g] at e
    linarith only [e]

  have odd_center_mass (q : ℕ) (hq : 0<q) (c : ℤ→ℝ)
      (per : Function.Periodic c ((10*q:ℕ):ℤ))
      (many : ∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1+1),
        ((2*m+1).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m+1):ℝ)) :
      4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k| := by
    have pairs := odd_center_fold q hq c per many
    have le (k : ℕ) : |oddFilter k+oddFilter (1-(k:ℤ))| ≤ |c k|+|c (1-(k:ℤ))| := by
      have e := pairs k
      rw [← e]
      exact abs_add_le .. 
    have h := sum_le_sum (s:=range (10*q)) (fun k _ => le k)
    rw [odd_ref_mass,sum_add_distrib,mass_flip c _ per] at h
    linarith
  have residue_count (n r : ℕ) (hr : r<5) :
      (∑ k ∈ range n, if k%5=r then 1 else 0) = (n+4-r)/5 := by
    induction n with
    | zero => simp; omega
    | succ n ih => rw [sum_range_succ,ih]; split <;> omega

  have paired_count (n : ℕ) (live : ℕ→Bool)
      (covers : ∀ j ≤ n, j%5 ≠ (n/2+if n%2=0 then 0 else 3)%5 →
        live j=true ∨ live (n-j)=true) :
      (2*n+4)/5 ≤ ((range (n+1)).filter (fun j => live j=true)).card := by
    let r := (n/2+if n%2=0 then 0 else 3)%5
    let v (k : ℕ) := if live k=true then 1 else 0
    have pair (j : ℕ) (hj : j ∈ range (n+1)) :
        1 ≤ (if j%5=r then 1 else 0)+v j+v (n-j) := by
      by_cases e : j%5=r
      · simp [e]; omega
      · rcases covers j (by simpa using hj) e with h|h <;> simp [e,v,h]
    have h := sum_le_sum (s:=range (n+1)) (fun j hj => pair j hj)
    have flip : (∑ j ∈ range (n+1), v (n-j)) = ∑ j ∈ range (n+1), v j := by
      simpa using sum_range_reflect v (n+1)
    have card : (∑ j ∈ range (n+1), v j) = ((range (n+1)).filter fun j => live j=true).card := by
      simp [v]
    rw [sum_add_distrib,sum_add_distrib,flip,card,residue_count _ _ (Nat.mod_lt _ (by decide))] at h
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
    have ar : 2*((2*n+4)/5)+(n+1+4-r)/5=n+1 := by
      obtain ⟨k,t,ht,he⟩ : ∃ k t:ℕ,t<10 ∧ n=10*k+t := ⟨n/10,n%10,Nat.mod_lt _ (by decide),by omega⟩
      dsimp [r]
      rw [he]
      interval_cases t <;> split <;> omega
    simp only [Nat.cast_id,r] at ar h
    omega

  have ternary_even_fold (c : ℤ→ℝ) (codes : ∀ z, ∃ i : Fin 3, c z=(i.val:ℝ)-1)
      (h : ∀ m : ℕ, (walk^[m+1] (fun z => c z-fiveFilter z)) 0=0) :
      ∀ z:ℤ, c z+c (-z)=fiveFilter z+fiveFilter (-z) := by
    have bound (z : ℤ) : c z≤1 := by
      obtain ⟨i,e⟩ := codes z
      rw [e]
      have eq : i.val≤2 := by omega
      exact_mod_cast (show ((i.val:ℤ)-1)≤1 by omega)
    have h1 := folded_of_positive_moments h 1
    have h4 := folded_of_positive_moments h 4
    norm_num [fiveFilter] at h1 h4
    have zero : c 0=0 := by
      obtain ⟨i,e⟩ := codes 0
      fin_cases i <;> norm_num at e <;> linarith only [e,h1,h4,bound 1,bound (-1),bound 4,bound (-4)]
    have pn (k : ℕ) : c k+c (-(k:ℤ))=fiveFilter k+fiveFilter (-(k:ℤ)) := by
      have he := folded_of_positive_moments h k
      simp only [zero,show fiveFilter 0=0 by norm_num [fiveFilter],sub_self,mul_zero] at he
      linarith only [he]
    intro z
    by_cases hz : 0≤z
    · simpa [Int.toNat_of_nonneg hz] using pn z.toNat
    · have hz' : 0≤-z := by omega
      simpa [Int.toNat_of_nonneg hz',add_comm] using pn (-z).toNat

  have ternary_odd_fold (c : ℤ→ℝ)
      (h : ∀ k : ℕ, c k+c (1-(k:ℤ))=oddFilter k+oddFilter (1-(k:ℤ))) :
      ∀ z : ℤ, c z+c (1-z)=oddFilter z+oddFilter (1-z) := by
    intro z
    by_cases hz : 0≤z
    · simpa [Int.toNat_of_nonneg hz] using h z.toNat
    · have hz' : 0≤1-z := by omega
      simpa [Int.toNat_of_nonneg hz',add_comm] using h (1-z).toNat

  have reflected_support (o : Bool) (c : ℤ→ℝ)
      (h : ∀ z, c z+c ((if o then 1 else 0)-z) =
        (if o then oddFilter else fiveFilter) z+(if o then oddFilter else fiveFilter) ((if o then 1 else 0)-z))
      (z : ℤ) (hz : z%5 ≠ if o then 3 else 0) :
      c z≠0 ∨ c ((if o then 1 else 0)-z)≠0 := by
    by_contra! no
    have eq := h z
    rw [no.1,no.2,zero_add] at eq
    have hl : 0≤z%5 := Int.emod_nonneg _ (by decide)
    have hu : z%5<5 := Int.emod_lt_of_pos _ (by decide)
    cases o <;> simp only [Bool.false_eq_true,if_false,if_true] at eq hz <;>
      simp only [oddFilter,fiveFilter] at eq <;>
      simp only [show (0-z)%5=(5-z%5)%5 by omega,show (1-z)%5=(6-z%5)%5 by omega] at eq <;>
      interval_cases z%5 <;> first | (norm_num at eq; done) | norm_num at hz

  have frequent_rigidity {P : ℕ→Prop} {Q : Prop}
      (h : (∃ᶠ m : ℕ in atTop,P m) → Q) : ∀ᶠ m : ℕ in atTop, P m → Q := by
    by_cases e : Q
    · exact .of_forall fun _ _ => e
    · have no : ∀ᶠ m : ℕ in atTop, ¬ P m := by by_contra he; exact e (h he)
      exact no.mono fun _ hn hp => (hn hp).elim

  have periodic_reference_optimal (p : ℕ) [NeZero p] :
      ∀ᶠ n : ℕ in atTop, ∀ pat : ZMod p → Fin 3,
        let w := fun k : ℕ => ((pat (k:ZMod p)).val:ℤ)-1
        (∑ k ∈ range (n+1), (n.choose k:ℤ)*w k) = (Nat.fib n:ℤ) →
          (2*n+4)/5 ≤ ((range (n+1)).filter fun k => w k≠0).card := by
    let c := fun (P : ZMod p → Fin 3) (z : ℤ) => ((P (z:ZMod p)).val:ℝ)-1
    have hp (P : ZMod p→Fin 3) : Function.Periodic (c P) ((10*p:ℕ):ℤ) := by intro z; simp [c]
    have ev : ∀ᶠ m:ℕ in atTop, ∀ P : ZMod p→Fin 3,
        (∑ j ∈ range (2*m+1),((2*m).choose j:ℝ)*c P ((j:ℤ)-m))=(Nat.fib (2*m):ℝ) →
        ∀ z:ℤ, c P z+c P (-z)=fiveFilter z+fiveFilter (-z) := by
      apply Filter.eventually_all.mpr
      intro P
      apply frequent_rigidity
      intro many
      exact ternary_even_fold _ (fun z => ⟨P _,rfl⟩) (even_center_fold p (NeZero.pos _) (c P) (hp P) many)
    have od : ∀ᶠ m:ℕ in atTop, ∀ P : ZMod p→Fin 3,
        (∑ j ∈ range (2*m+1+1),((2*m+1).choose j:ℝ)*c P ((j:ℤ)-m))=(Nat.fib (2*m+1):ℝ) →
        ∀ z:ℤ, c P z+c P (1-z)=oddFilter z+oddFilter (1-z) := by
      apply Filter.eventually_all.mpr
      intro P
      apply frequent_rigidity
      intro many
      exact ternary_odd_fold _ (odd_center_fold p (NeZero.pos _) (c P) (hp P) many)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ev.and od)
    filter_upwards [eventually_ge_atTop (2*M)] with n hn
    intro pat w h
    let m := n/2
    let P (z:ZMod p) := pat (z+(m:ZMod p))
    have unshift (k : ℕ) : c P ((k:ℤ)-m)=(w k:ℝ) := by simp [c,P,w]
    have hn' : m≥M := by dsimp [m]; omega
    have rr : n=2*m ∨ n=2*m+1 := by dsimp [m]; omega
    have he : (∑ k ∈ range (n+1), (n.choose k:ℝ)*c P ((k:ℤ)-m))=(Nat.fib n:ℝ) := by
      simpa only [unshift,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using congrArg ((↑):ℤ→ℝ) h
    have final := paired_count n (fun k => decide (w k≠0))
    simp only [decide_eq_true_eq] at final
    apply final
    intro j hj residue
    let z : ℤ := (j:ℤ)-m
    have us : c P z = (w j:ℝ) := unshift j
    rcases rr with e|e
    · have folded := (hM m hn').1 P (by rwa [←e])
      have zz : ((n-j:ℕ):ℤ)-m= -z := by rw [Nat.cast_sub hj]; dsimp [z]; omega
      have pair := reflected_support false (c P) (by simpa using folded) z (by
        simp only [Bool.false_eq_true,if_false]
        dsimp [z,m]
        dsimp [m] at e
        simp only [if_pos (show n%2=0 by omega),Nat.add_zero] at residue
        omega)
      simp only [Bool.false_eq_true,if_false,zero_sub,us,←zz,unshift,Int.cast_ne_zero] at pair
      exact pair
    · have folded := (hM m hn').2 P (by rwa [←e])
      have zz : ((n-j:ℕ):ℤ)-m=1-z := by rw [Nat.cast_sub hj]; dsimp [z]; omega
      have pair := reflected_support true (c P) (by simpa using folded) z (by
        simp only [if_true]
        dsimp [z,m]
        dsimp [m] at e
        simp only [if_neg (show n%2≠0 by omega)] at residue
        omega)
      simp only [if_true,us,←zz,unshift,Int.cast_ne_zero] at pair
      exact pair
  exact ⟨reference, adaptive_period_mass, even_center_mass, odd_center_mass, periodic_reference_optimal⟩

theorem reference_explicit :
    ∀ n : ℕ,
    let p := (univ : Finset (Fin (n+1))).filter fun k => k.val%5=(n/2 + if n%2=0 then 1 else 0)%5
    let m := (univ : Finset (Fin (n+1))).filter fun k => k.val%5=(n/2+2)%5
    Disjoint p m ∧ (∑ k ∈ p, (n.choose k.val:ℤ)) - (∑ k ∈ m, (n.choose k.val:ℤ)) =
      (Nat.fib n:ℤ) ∧ p.card+m.card=(2*n+4)/5 := (periodic_aux Unit).1

theorem adaptive_period_mass {ι : Type*} [Finite ι] :
    ∀ (q : ℕ), 0 < q → ∀ (c : ι → ℤ → ℝ), (∀ i, Function.Periodic (c i) ((10*q:ℕ):ℤ)) →
    ∀ᶠ j : ℕ in atTop, ∀ i : ι,
      (∑ k ∈ range (2*(10*q*j)+1), ((2*(10*q*j)).choose k:ℝ)*c i k) =
        (Nat.fib (2*(10*q*j)):ℝ) → 4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k| := (periodic_aux ι).2.1

private theorem absolute_blocks (L s : ℕ) (c : ℤ → ℝ) (per : Function.Periodic c (L:ℤ)) :
    ∑ k ∈ range (L*s), |c k| = (s:ℝ)*∑ k ∈ range L, |c k| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_add,Nat.cast_mul,add_comm,mul_comm (L:ℤ),per.nat_mul s]

theorem adaptive_period_obstruction {ι : Type*} [Finite ι] (q : ℕ) (hq : 0 < q)
    (c : ι → ℤ → ℝ) (per : ∀ i, Function.Periodic (c i) ((10*q:ℕ):ℤ)) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ι, let n := 2*(10*q*j)
      (∑ k ∈ range (n+1), (n.choose k:ℝ)*c i k) = (Nat.fib n:ℝ) →
        (((n+2)/3+2 : ℕ):ℝ) < ∑ k ∈ range (n+1), |c i k| := by
  filter_upwards [adaptive_period_mass q hq c per, eventually_ge_atTop 4] with j hm hj
  intro i n h
  have lb := mul_le_mul_of_nonneg_left (hm i h) (show 0≤((2*j:ℕ):ℝ) by positivity)
  have eq : n = (10*q)*(2*j) := by dsimp [n]; ring
  rw [Finset.sum_range_succ,eq,absolute_blocks _ _ _ (per i)]
  have qj : 4 ≤ q*j := le_trans hj (Nat.le_mul_of_pos_left _ hq)
  have intb : (n+2)/3+2 < 8*(q*j) := by
    change (2*(10*q*j)+2)/3+2 < 8*(q*j)
    rw [show 2*(10*q*j)=20*(q*j) by ring]
    omega
  have realb : (((n+2)/3+2 : ℕ):ℝ) < ((2*j:ℕ):ℝ)*(4*q) := by
    exact_mod_cast (show (n+2)/3+2 < (2*j)*(4*q) by nlinarith only [intb])
  rw [eq] at realb
  linarith only [realb,lb,abs_nonneg (c i (((10*q)*(2*j):ℕ):ℤ))]

/-- For any bounded period, all its ternary templates fail Huber's size
bound on every sufficiently large row in an explicit arithmetic progression.
The template, including its signs and phase, may be chosen anew on each row. -/
theorem periodic_signed_obstruction (p : ℕ) [NeZero p] :
    ∀ᶠ j : ℕ in atTop, ∀ pat : ZMod p → Fin 3,
      let n := 2*(10*p*j)
      let w := fun k : ℕ => ((pat (k:ZMod p)).val:ℤ)-1
      (∑ k ∈ range (n+1), (n.choose k:ℤ)*w k) = (Nat.fib n:ℤ) →
        (n+2)/3+2 < ((range (n+1)).filter fun k => w k ≠ 0).card := by
  let c := fun (pat : ZMod p → Fin 3) (k : ℤ) => ((pat (k:ZMod p)).val:ℝ)-1
  have per (pat : ZMod p → Fin 3) : Function.Periodic (c pat) ((10*p:ℕ):ℤ) := by
    intro k
    simp [c]
  have weight (i : Fin 3) : |(i.val:ℝ)-1| =
      (if (i.val:ℤ)-1 ≠ 0 then (1:ℝ) else 0) := by fin_cases i <;> norm_num
  filter_upwards [adaptive_period_obstruction p (NeZero.pos _) c per] with j hj
  intro pat n w h
  have he : (∑ k ∈ range (n+1), (n.choose k:ℝ)*c pat k) = (Nat.fib n:ℝ) := by
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast,
      c, w] using congrArg ((↑) : ℤ → ℝ) h
  have t := hj pat he
  change (((n+2)/3+2:ℕ):ℝ) < ∑ k ∈ range (n+1), |c pat k| at t
  simp only [c,Int.cast_natCast,weight] at t
  rw [Finset.sum_boole] at t
  exact_mod_cast t

theorem even_center_mass (q : ℕ) (hq : 0<q) (c : ℤ→ℝ)
    (per : Function.Periodic c ((10*q:ℕ):ℤ))
    (many : ∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1),
      ((2*m).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m):ℝ)) :
    4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k| := (periodic_aux Unit).2.2.1 q hq c per many

theorem odd_center_mass (q : ℕ) (hq : 0<q) (c : ℤ→ℝ)
    (per : Function.Periodic c ((10*q:ℕ):ℤ))
    (many : ∃ᶠ m : ℕ in atTop, (∑ j ∈ range (2*m+1+1),
      ((2*m+1).choose j:ℝ)*c ((j:ℤ)-m)) = (Nat.fib (2*m+1):ℝ)) :
    4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k| := (periodic_aux Unit).2.2.2.1 q hq c per many

theorem cycle_mass_shift (c : ℤ→ℝ) (L s : ℕ) (hp : Function.Periodic c (L:ℤ)) :
    ∑ k ∈ range L, |c ((k:ℤ)+s)| = ∑ k ∈ range L, |c k| := by
  induction s with
  | zero => simp
  | succ s ih =>
    have u := sum_range_succ' (fun k : ℕ => |c ((k:ℤ)+s)|) L
    have v := sum_range_succ (fun k : ℕ => |c ((k:ℤ)+s)|) L
    rw [add_comm (L:ℤ),hp] at v
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at u
    simp only [Nat.cast_succ,show ∀ k : ℕ, (k:ℤ)+(s+1)=k+1+s by intro k; ring]
    linarith only [u,v,ih]


theorem all_rows_cost (q n : ℕ) (hq : 0<q) (hn : 100*q ≤ n) (c : ℤ → ℝ)
    (per : Function.Periodic c ((10*q:ℕ):ℤ)) (hm : 4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c k|) :
    (((n+2)/3+2:ℕ):ℝ) < ∑ k ∈ range (n+1), |c k| := by
  let s := (n+1)/(10*q)
  have hL : 0 < 10*q := by omega
  have full : 10*q*s ≤ n+1 := Nat.mul_div_le _ _
  have nxt : n+1 < 10*q*(s+1) := by
    have h := Nat.mod_lt (n+1) hL
    have h' := Nat.mod_add_div (n+1) (10*q)
    change (n+1) < 10*q*((n+1)/(10*q)+1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have steps : 10 ≤ s := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have lb := Nat.mul_le_mul_left q steps
  have num : (n+2)/3+2 < s*(4*q) := by
    have div := Nat.mod_add_div (n+2) 3
    nlinarith only [nxt,lb,hq,div,Nat.zero_le ((n+2)%3)]
  have hv := mul_le_mul_of_nonneg_left hm (show 0≤(s:ℝ) by positivity)
  calc
    _ < (s:ℝ) * (4*(q:ℝ)) := by exact_mod_cast num
    _ ≤ _ := hv
    _ = ∑ k ∈ range (10*q*s), |c k| := (absolute_blocks _ _ c per).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono full)
      (fun k _ _ => abs_nonneg _)


private theorem center_eventually {ι : Type*} [Finite ι] (q : ℕ) (hq : 0<q)
    (c : ι→ℤ→ℝ) (per : ∀ i, Function.Periodic (c i) ((10*q:ℕ):ℤ)) :
    ∀ᶠ m : ℕ in atTop, ∀ i : ι,
      ((∑ k ∈ range (2*m+1), ((2*m).choose k:ℝ)*c i ((k:ℤ)-m)) = (Nat.fib (2*m):ℝ) ∨
        (∑ k ∈ range (2*m+1+1), ((2*m+1).choose k:ℝ)*c i ((k:ℤ)-m)) = (Nat.fib (2*m+1):ℝ)) →
      4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k| := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h : 4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k|
  · exact .of_forall fun _ _ => h
  · have en : ∀ᶠ m:ℕ in atTop, ¬ (∑ k ∈ range (2*m+1), ((2*m).choose k:ℝ)*c i ((k:ℤ)-m)) =
        (Nat.fib (2*m):ℝ) := by
      by_contra h'
      exact h (even_center_mass q hq (c i) (per i) h')
    have od : ∀ᶠ m:ℕ in atTop, ¬ (∑ k ∈ range (2*m+1+1), ((2*m+1).choose k:ℝ)*c i ((k:ℤ)-m)) =
        (Nat.fib (2*m+1):ℝ) := by
      by_contra h'
      exact h (odd_center_mass q hq (c i) (per i) h')
    filter_upwards [en,od] with m h₁ h₂
    exact fun e => (e.elim h₁ h₂).elim

/-- Beyond a common finite threshold, every matching template of a finite
periodic family has mean absolute coefficient at least two fifths. -/
theorem all_period_mass {ι : Type*} [Finite ι] (q : ℕ) (hq : 0<q)
    (c : ι→ℤ→ℝ) (per : ∀ i, Function.Periodic (c i) ((10*q:ℕ):ℤ)) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι,
      (∑ k ∈ range (n+1), (n.choose k:ℝ)*c i k) = (Nat.fib n:ℝ) →
      4*(q:ℝ) ≤ ∑ k ∈ range (10*q), |c i k| := by
  let L := 10*q
  have hL : 0<L := by dsimp [L]; omega
  let shifted (i : ι × Fin L) (z : ℤ) := c i.1 (z+i.2.val)
  have ps (i : ι × Fin L) : Function.Periodic (shifted i) (L:ℤ) := by
    intro z
    dsimp [shifted]
    rw [add_right_comm,per]
  obtain ⟨m₀, hm⟩ := eventually_atTop.mp (center_eventually q hq shifted ps)
  filter_upwards [eventually_ge_atTop (2*m₀)] with n hn
  intro i e
  let m := n/2
  let s : Fin L := ⟨m%L,Nat.mod_lt _ hL⟩
  have eq (k : ℕ) : shifted (i,s) ((k:ℤ)-m) = c i k := by
    change c i ((k:ℤ)-m+(m%L:ℕ))=c i k
    have md : ((m%L:ℕ):ℤ)+(L:ℤ)*(m/L:ℕ)=m := by exact_mod_cast Nat.mod_add_div m L
    rw [show (k:ℤ)-m+(m%L:ℕ)=k-(m/L:ℕ)*(L:ℤ) by linarith only [md]]
    exact (per i).sub_int_mul_eq _
  have mlarge : m₀ ≤ m := by dsimp [m]; omega
  have centered := hm m mlarge (i,s)
  have rr : n=2*m ∨ n=2*m+1 := by dsimp [m]; omega
  have mass : 4*(q:ℝ) ≤ ∑ k ∈ range L, |shifted (i,s) k| := by
    apply centered
    simp_rw [eq]
    rcases rr with v|v
    · exact Or.inl (by rwa [←v])
    · exact Or.inr (by rwa [←v])
  change 4*(q:ℝ) ≤ ∑ k ∈ range L, |c i ((k:ℤ)+s.val)| at mass
  rwa [cycle_mass_shift _ _ _ (per i)] at mass

/-- No bounded-period strategy, even with a row-dependent template, can realize
the conjectured support bound for any sufficiently large row. -/
theorem all_periodic_signed_obstruction (p : ℕ) [NeZero p] :
    ∀ᶠ n : ℕ in atTop, ∀ pat : ZMod p → Fin 3,
      let w := fun k : ℕ => ((pat (k:ZMod p)).val:ℤ)-1
      (∑ k ∈ range (n+1), (n.choose k:ℤ)*w k) = (Nat.fib n:ℤ) →
        (n+2)/3+2 < ((range (n+1)).filter fun k => w k≠0).card := by
  let c := fun (pat : ZMod p → Fin 3) (k : ℤ) => ((pat (k:ZMod p)).val:ℝ)-1
  have per (pat : ZMod p → Fin 3) : Function.Periodic (c pat) ((10*p:ℕ):ℤ) := by
    intro k
    simp [c]
  have weight (i : Fin 3) : |(i.val:ℝ)-1| =
      (if (i.val:ℤ)-1 ≠ 0 then (1:ℝ) else 0) := by fin_cases i <;> norm_num
  filter_upwards [all_period_mass p (NeZero.pos _) c per,eventually_ge_atTop (100*p)] with n hm hn
  intro pat w h
  have he : (∑ k ∈ range (n+1), (n.choose k:ℝ)*c pat k) = (Nat.fib n:ℝ) := by
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast,c,w]
      using congrArg ((↑) : ℤ → ℝ) h
  have bound := all_rows_cost p n (NeZero.pos _) hn (c pat) (per pat) (hm pat he)
  simp only [c,Int.cast_natCast,weight] at bound
  rw [Finset.sum_boole] at bound
  exact_mod_cast bound

theorem periodic_reference_optimal (p : ℕ) [NeZero p] :
    ∀ᶠ n : ℕ in atTop, ∀ pat : ZMod p → Fin 3,
      let w := fun k : ℕ => ((pat (k:ZMod p)).val:ℤ)-1
      (∑ k ∈ range (n+1), (n.choose k:ℤ)*w k) = (Nat.fib n:ℤ) →
        (2*n+4)/5 ≤ ((range (n+1)).filter fun k => w k≠0).card := (periodic_aux Unit).2.2.2.2 p

end Fib743

open Finset
namespace Fib743

/-- Sum a full signed row by folding symmetric positions. -/
theorem folded_value (n : ℕ) (v : ℕ → ℤ) :
    (∑ k ∈ range (n/2+1), (v k + if 2*k=n then 0 else v (n-k)) * (n.choose k:ℤ)) =
      ∑ i ∈ range (n+1), v i*(n.choose i:ℤ) := by
  rw [fold_range n (fun i => v i*(n.choose i:ℤ))]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := by have := mem_range.mp hk; omega
  rw [Nat.choose_symm h]
  split <;> ring

/-- An exchange in an odd half-row has zero value precisely when its neighboring
coefficient sums are orthogonal to the preceding even half-row. -/
theorem adjacent_exchange (m : ℕ) (z : ℕ → ℤ) (edge : z (m+1) = 0) :
    ∑ k ∈ range (m+1), z k*((2*m+1).choose k : ℤ) =
      ∑ k ∈ range (m+1), (z k+z (k+1))*((2*m).choose k : ℤ) := by
  simp_rw [add_mul]
  rw [sum_add_distrib]
  have h (k : ℕ) :
      z (k+1)*((2*m+1).choose (k+1) : ℤ) =
        z (k+1)*((2*m).choose (k+1):ℤ) + z (k+1)*((2*m).choose k:ℤ) := by
    rw [Nat.choose_succ_succ,Nat.cast_add]
    ring
  rw [sum_range_succ' (fun k => z k*((2*m+1).choose k:ℤ)),
    sum_range_succ' (fun k => z k*((2*m).choose k:ℤ)),
    sum_range_succ (fun k => z (k+1)*((2*m).choose k:ℤ))]
  simp_rw [h]
  rw [sum_add_distrib,edge]
  simp only [zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  ring

theorem explicit_to_sum (n a b : ℕ) :
    let v := fun k : ℕ => (if k%5=a%5 then (1:ℤ) else 0) -
      (if k%5=b%5 then (1:ℤ) else 0)
    (∑ i : Fin (n+1) with i.val%5=a%5, (n.choose i.val:ℤ)) -
      (∑ i : Fin (n+1) with i.val%5=b%5, (n.choose i.val:ℤ)) =
      ∑ i ∈ range (n+1), v i*(n.choose i:ℤ) := by
  dsimp only
  rw [sum_filter,sum_filter,Fin.sum_univ_eq_sum_range
    (fun k => if k%5=a%5 then (n.choose k:ℤ) else 0),
    Fin.sum_univ_eq_sum_range (fun k => if k%5=b%5 then (n.choose k:ℤ) else 0),
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  split <;> split <;> simp_all

end Fib743
open Finset
namespace Fib743

theorem baseline (n : ℕ) :
    let a := n/2 + if n%2=0 then 1 else 0
    let b := n/2+2
    let v := fun k : ℕ => (if k%5=a%5 then (1:ℤ) else 0) - (if k%5=b%5 then (1:ℤ) else 0)
    ∑ k ∈ range (n/2+1), (v k + if 2*k=n then 0 else v (n-k))*(n.choose k:ℤ) = (Nat.fib n:ℤ) := by
  dsimp only
  rw [folded_value,←explicit_to_sum]
  exact (reference_explicit n).2.1

end Fib743
