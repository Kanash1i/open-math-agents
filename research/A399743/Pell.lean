import Exchange

namespace PascalSavings

def pellPair : ℕ → ℕ × ℕ
  | 0 => (195025,275807)
  | t+1 =>
    let (x,y) := pellPair t
    (768398401*x+543339720*y,1086679440*x+768398401*y)

theorem pellPair_spec (t : ℕ) :
    let (x,y) := pellPair t
    x%120=25 ∧ y%120=47 ∧ y+12≤2*x ∧ x+7≤y ∧ y^2+1=2*x^2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨x,y,h⟩ : ∃ x y, pellPair t = (x,y) := ⟨_,_,rfl⟩
    simp only [pellPair,h] at ih ⊢
    obtain ⟨hx,hy,hd,hg,hp⟩ := ih
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    linear_combination hp

def pellRow (t : ℕ) : ℕ := ((pellPair t).1+(pellPair t).2-2)/2

theorem pellRow_strict : StrictMono pellRow := by
  apply strictMono_nat_of_lt_succ
  intro t
  obtain ⟨x,y,h⟩ : ∃ x y, pellPair t = (x,y) := ⟨_,_,rfl⟩
  have hspec := pellPair_spec t
  simp only [pellRow,pellPair,h] at hspec ⊢
  omega

theorem save_two (t : ℕ) : Witness (pellRow t) ((2*pellRow t+4)/5-2) := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, pellPair t = (x,y) := ⟨_,_,rfl⟩
  have hall := pellPair_spec t
  simp only [hxy] at hall
  obtain ⟨hx,hy,hxy1,hxy2,hpell⟩ := hall
  let n := pellRow t
  let k := (x-3)/2
  let u := (n-2)/3
  have hn0 : n=(x+y-2)/2 := by simp [n,pellRow,hxy]
  have hk0 : 2*k+3=x := by dsimp [k]; omega
  have hn : n%60=35 := by omega
  have hn' : n%30=5 := by omega
  have hk : k%60=11 := by omega
  have hu : n=3*u+2 := by dsimp [u]; omega
  have sep : u+1<k := by omega
  have hb : 2*(k+2)<n := by omega
  have he₂ : n.choose (k+2)=2*n.choose k := by
    apply skip_double
    have ha : n-k = (n-(k+1))+1 := by omega
    have hb : y=2*(n-(k+1))+1 := by omega
    rw [← hk0,hb] at hpell
    rw [ha]
    nlinarith [hpell]
  have he₁ : n.choose (u+1)=2*n.choose u := by simpa only [← hu] using adjacent_double u
  obtain ⟨hs,hop⟩ := adjacent_signs hu (Or.inl hn')
  have hsg : ref n k= -1 ∧ ref n (k+2)=1 := by
    unfold ref Sign
    simp (disch := omega) only [if_pos,if_neg]
    decide
  let w := changePair (ref n) u (u+1)
  have ⟨hc,hv,hw⟩ := changePair_spec n u (u+1) (ref n) (by omega) (by omega) hs hop he₁ (ref_cap n)
  have hs₁ : w k= -1 := by simpa [w,changePair,show k≠u by omega,show k≠u+1 by omega] using hsg.1
  have hs₂ : w (k+2)=1 := by
    simpa [w,changePair,show k+2≠u by omega,show k+2≠u+1 by omega] using hsg.2
  have ⟨hc',hv',hw'⟩ := changePair_spec n k (k+2) w (by omega) (by omega)
      (by rw [hs₁]; decide) (by rw [hs₁,hs₂]; decide) he₂ hc
  apply (Fib743.folded_iff n _ _).mp
  exact ⟨_,hc',hv'.trans (hv.trans (ref_value n)),by
    have hcost := ref_cost n
    change cost n _ ≤ (2*n+4)/5-2
    change cost n w+1=cost n (ref n) at hw
    omega⟩

#print axioms save_one
#print axioms save_two
#print axioms pellRow_strict

end PascalSavings
