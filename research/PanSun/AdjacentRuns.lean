import PanSun

/-! Adjacent Legendre symbols at the two ends of a long constant run. -/
namespace PanSun
open PrimeRuns

/-- The forward direction uses the smaller prime as numerator. -/
noncomputable def adjacent (backward : Bool) (n : ℕ) : ℤ :=
  if backward then symbol (n+1) n else symbol n (n+1)

private theorem bracket {P : ℕ → Prop} {a s m : ℕ} (ha : a < s) (bad : ¬P a)
    (good : ∀ i < m, P (s+i)) (later : ∃ b, s+m ≤ b ∧ ¬P b) :
    ∃ l r, a ≤ l ∧ l < s ∧ s+m ≤ r ∧ ¬P l ∧ ¬P r ∧ ∀ k, l < k → k < r → P k := by
  classical
  let X := (Finset.range s).filter (fun i => ¬P i)
  have haX : a ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,bad⟩
  let l := X.max' ⟨a,haX⟩
  have hlX : l ∈ X := X.max'_mem _
  obtain ⟨hls,hlbad⟩ := Finset.mem_filter.mp hlX
  refine ⟨l,Nat.find later,X.le_max' _ haX,Finset.mem_range.mp hls,(Nat.find_spec later).1,
    hlbad,(Nat.find_spec later).2,?_⟩
  intro k hlk hkr
  by_contra hk
  by_cases hks : k < s
  · have hkX : k∈X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hks,hk⟩
    exact (Nat.not_le_of_gt hlk) (X.le_max' _ hkX)
  · by_cases hkm : k < s+m
    · have h := good (k-s) (by omega)
      rw [show s+(k-s)=k by omega] at h
      exact hk h
    · exact (Nat.find_min later hkr) ⟨by omega,hk⟩

private theorem adjacent_sign (back : Bool) (n : ℕ) (hn : 1 < n) :
    adjacent back n=1 ∨ adjacent back n= -1 := by
  have hp (i : ℕ) : (pr i).Prime := Nat.prime_nth_prime _
  have inc : pr n < pr (n+1) := by
    unfold pr
    apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
    omega
  have hc := (Nat.coprime_primes (hp n) (hp (n+1))).mpr inc.ne
  cases back <;> simp only [adjacent,Bool.false_eq_true,if_false,if_true,symbol_eq]
  · exact jacobiSym.eq_one_or_neg_one hc
  · exact jacobiSym.eq_one_or_neg_one hc.symm

private theorem opposite_after (back : Bool) {ε : ℤ} (he : ε=1 ∨ ε= -1) (N : ℕ) :
    ∃ a>N, 1 < a ∧ adjacent back a= -ε := by
  have ho : -ε=1 ∨ -ε= -1 := by omega
  obtain ⟨_,_,h⟩ := theorem_1_3 1 (by decide)
  obtain ⟨a,ha,gt⟩ := (h (-ε) (-ε) ho ho).exists_gt N
  obtain ⟨h1,_,pairs⟩ := ha
  have pair := pairs 0 1 (by decide) (by decide)
  simp only [Nat.add_zero] at pair
  exact ⟨a,gt,h1,by cases back <;> simp [adjacent,pair]⟩

/-- For either orientation, arbitrarily far along the primes a finite run of at least
m equal adjacent signs has an opposite sign immediately on both sides. The run
contains a bounded-span core whose ordered pair symbols match any two chosen signs. -/
theorem bracketed_core (m : ℕ) (hm : 0 < m) : ∃ C : ℕ, 0 < C ∧
    ∀ (back : Bool) (fwd rev : ℤ), (fwd=1 ∨ fwd= -1) → (rev=1 ∨ rev= -1) →
    let ε := if back then rev else fwd
    ∀ N : ℕ, ∃ l s r : ℕ, N < l ∧ 1 < l ∧ l < s ∧ s+m ≤ r ∧
      adjacent back l= -ε ∧ adjacent back r= -ε ∧
      (∀ k, l < k → k < r → adjacent back k=ε) ∧ pr (s+m)-pr s  ≤  C ∧
      ∀ i j : ℕ, i < j → j ≤ m → symbol (s+i) (s+j)=fwd ∧ symbol (s+j) (s+i)=rev := by
  obtain ⟨C,hC,rows⟩ := theorem_1_3 m hm
  refine ⟨C,hC,?_⟩
  intro back f v hf hv
  let ε := if back then v else f
  have he : ε=1 ∨ ε= -1 := by cases back <;> assumption
  dsimp only
  intro N
  obtain ⟨a,haN,ha,hab⟩ := opposite_after back he N
  obtain ⟨s,sc,has⟩ := (rows f v hf hv).exists_gt a
  obtain ⟨_,span,core⟩ := sc
  obtain ⟨b,hb,_,hbad⟩ := opposite_after back he (s+m)
  have seed (i : ℕ) (hi : i < m) : adjacent back (s+i)=ε := by
    have h := core i (i+1) (by omega) (by omega)
    rw [←Nat.add_assoc] at h
    cases back <;> simp [adjacent,ε,h]
  have ne : -ε ≠ ε := by omega
  obtain ⟨l,r,hal,hls,hsr,hl,hr,inside⟩ := bracket (P:=fun k => adjacent back k=ε) has
    (hab ▸ ne) seed ⟨b,by omega,hbad ▸ ne⟩
  have to_opposite {k : ℕ} (hk : 1 < k) (h : adjacent back k  ≠  ε) : adjacent back k= -ε := by
    have := adjacent_sign back k hk
    omega
  exact ⟨l,s,r,by omega,by omega,hls,hsr,to_opposite (by omega) hl,
    to_opposite (by omega) hr,inside,span,core⟩

#print axioms bracketed_core
/-- Both requested words occur arbitrarily far out. The first word has its opposite
sign at the right end, the second at the left end. -/
theorem adjacent_patterns (m : ℕ) (hm : 0 < m) (back : Bool) (ε : ℤ) (he : ε=1 ∨ ε= -1) :
    Set.Infinite {n : ℕ | 1 < n ∧ (∀ i < m, adjacent back (n+i)=ε) ∧ adjacent back (n+m)= -ε} ∧
    Set.Infinite {n : ℕ | 1 < n ∧ adjacent back n= -ε ∧ ∀ i < m, adjacent back (n+1+i)=ε} := by
  obtain ⟨_,_,rows⟩ := bracketed_core m hm
  have get (N : ℕ) := rows back ε ε he he N
  simp only [ite_self] at get
  constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro N <;>
    obtain ⟨l,s,r,large,pos,ls,sr,hl,hr,interior,_,_⟩ := get N
  · refine ⟨r-m,⟨by omega,fun i hi => interior _ (by omega) (by omega),?_⟩,by omega⟩
    rwa [show r-m+m=r by omega]
  · exact ⟨l,⟨pos,hl,fun i hi => interior _ (by omega) (by omega)⟩,large⟩

/-- Fix the direction of every pair while a block of consecutive primes moves. -/
noncomputable def oriented (back : Bool) (a b : ℕ) : ℤ := if back then symbol b a else symbol a b

def homogeneous (back : Bool) (ε : ℤ) (n m : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ m → oriented back (n+i) (n+j)=ε

private theorem oriented_sign (back : Bool) {a b : ℕ} (ha : 1 < a) (hab : a < b) :
    oriented back a b=1 ∨ oriented back a b= -1 := by
  have hp (i : ℕ) : (pr i).Prime := Nat.prime_nth_prime _
  have hne : pr a ≠ pr b := by
    apply ne_of_lt
    apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
    omega
  have hc := (Nat.coprime_primes (hp a) (hp b)).mpr hne
  cases back <;> simp only [oriented,Bool.false_eq_true,if_false,if_true,symbol_eq]
  · exact jacobiSym.eq_one_or_neg_one hc
  · exact jacobiSym.eq_one_or_neg_one hc.symm

private theorem right_edge (back : Bool) {ε : ℤ} (he : ε=1 ∨ ε= -1) {s m : ℕ} (hs : 1 < s)
    (inside : homogeneous back ε s m) (outside : ¬homogeneous back ε (s+1) m) :
    ∃ i, 0 < i ∧ i ≤ m ∧ oriented back (s+i) (s+m+1)= -ε := by
  unfold homogeneous at outside
  push Not at outside
  obtain ⟨i,j,hij,hjm,miss⟩ := outside
  have hj : j=m := by
    by_contra h
    have := inside (i+1) (j+1) (by omega) (by omega)
    apply miss
    rw [show s+1+i=s+(i+1) by omega,show s+1+j=s+(j+1) by omega]
    exact this
  subst j
  rw [show s+1+i=s+(i+1) by omega,show s+1+m=s+m+1 by omega] at miss
  have := oriented_sign back (a:=s+(i+1)) (b:=s+m+1) (by omega) (by omega)
  exact ⟨i+1,by omega,by omega,by omega⟩

private theorem left_edge (back : Bool) {ε : ℤ} (he : ε=1 ∨ ε= -1) {s m : ℕ} (hs : 1 < s)
    (outside : ¬homogeneous back ε s m) (inside : homogeneous back ε (s+1) m) :
    ∃ j, 0 < j ∧ j ≤ m ∧ oriented back s (s+j)= -ε := by
  unfold homogeneous at outside
  push Not at outside
  obtain ⟨i,j,hij,hjm,miss⟩ := outside
  have hi : i=0 := by
    by_contra h
    have eq := inside (i-1) (j-1) (by omega) (by omega)
    rw [show s+1+(i-1)=s+i by omega,show s+1+(j-1)=s+j by omega] at eq
    exact miss eq
  subst i
  simp only [Nat.add_zero] at miss
  have := oriented_sign back (a:=s) (b:=s+j) hs (by omega)
  exact ⟨j,by omega,hjm,by omega⟩

/-- A homogeneous window of m+1 primes can be followed by a prime having the
opposite symbol with at least one of its last m members. The entrance version
holds at the other end of the same stretch of homogeneous windows. -/
theorem homogeneous_window_boundaries (m : ℕ) (hm : 0 < m) (back : Bool) (ε : ℤ) (he : ε=1 ∨ ε= -1)
    (N : ℕ) : ∃ l r, N < l ∧ 1 < l ∧ l < r ∧
      (∀ s, l < s → s ≤ r → homogeneous back ε s m) ∧
      (∃ j, 0 < j ∧ j ≤ m ∧ oriented back l (l+j)= -ε) ∧
      (∃ i, 0 < i ∧ i ≤ m ∧ oriented back (r+i) (r+m+1)= -ε) := by
  obtain ⟨a,haN,ha,hab⟩ := opposite_after back he N
  obtain ⟨_,_,hsome⟩ := theorem_1_3 m hm
  obtain ⟨s,hs,has⟩ := (hsome ε ε he he).exists_gt a
  obtain ⟨_,_,core⟩ := hs
  obtain ⟨b,hb,_,hbad⟩ := opposite_after back he (s+1)
  have bad {k : ℕ} (h : adjacent back k= -ε) : ¬homogeneous back ε k m := by
    intro good
    have e := good 0 1 (by decide) (by omega)
    change oriented back (k+0) (k+1)=ε at e
    simp only [Nat.add_zero] at e
    change oriented back k (k+1)= -ε at h
    omega
  have seed : homogeneous back ε s m := by
    intro i j hi hj
    have ⟨f,v⟩ := core i j hi hj
    cases back <;> simp [oriented,f,v]
  obtain ⟨l,t,hal,hls,hst,hl,ht,middle⟩ := bracket (P:=fun k => homogeneous back ε k m)
    (m:=1) has (bad hab) (by intro i hi; simpa [show i=0 by omega] using seed)
    ⟨b,by omega,bad hbad⟩
  have good (u : ℕ) (hu : l < u) (hu' : u ≤ t-1) := middle u hu (by omega)
  have last : ¬homogeneous back ε (t-1+1) m := by rwa [show t-1+1=t by omega]
  exact ⟨l,t-1,by omega,by omega,by omega,good,left_edge back he (by omega) hl (good _ (by omega) (by omega)),
    right_edge back he (by omega) (good _ (by omega) (le_refl _)) last⟩

#print axioms adjacent_patterns
#print axioms homogeneous_window_boundaries
end PanSun
