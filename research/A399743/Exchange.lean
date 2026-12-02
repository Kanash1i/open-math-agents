import Reference

/-! Two disjoint, row-dependent replacements in the periodic representation of A399743.
Reference uses the public theorems of @connoranderson in Left to Solve R1 (#36770). -/
namespace PascalSavings
open Finset

def cost (n : ℕ) (w : ℕ → ℤ) := ∑ i ∈ range (n/2+1), (w i).natAbs
def value (n : ℕ) (w : ℕ → ℤ) := ∑ i ∈ range (n/2+1), w i * (n.choose i : ℤ)
def cap (n : ℕ) (w : ℕ → ℤ) := ∀ k ≤ n/2, (w k).natAbs ≤ if 2*k=n then 1 else 2
def Sign (n k : ℕ) : ℤ :=
  (if k%5=(n/2 + if n%2=0 then 1 else 0)%5 then 1 else 0) -
  (if k%5=(n/2+2)%5 then 1 else 0)
def ref (n k : ℕ) : ℤ := Sign n k + if 2*k=n then 0 else Sign n (n-k)
def Witness (n b : ℕ) :=
  ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
    (∑ i ∈ p, (n.choose i.val:ℤ))-(∑ i ∈ m, (n.choose i.val:ℤ))=(Nat.fib n:ℤ) ∧
    p.card+m.card≤b

theorem ref_value (n : ℕ) : value n (ref n) = Nat.fib n := Fib743.baseline n

theorem ref_cap (n : ℕ) : cap n (ref n) := by
  have hs (i : ℕ) : -1 ≤ Sign n i ∧ Sign n i ≤ 1 := by
    unfold Sign
    split_ifs <;> decide
  intro k hk
  have := hs k
  have := hs (n-k)
  unfold ref
  split <;> omega

theorem ref_cost (n : ℕ) : cost n (ref n) ≤ (2*n+4)/5 := by
  let a := n/2 + if n%2=0 then 1 else 0
  let b := n/2+2
  let t (i : ℕ) : ℕ := (if i%5=a%5 then 1 else 0) + (if i%5=b%5 then 1 else 0)
  have h (i : ℕ) : (Sign n i).natAbs ≤ t i := by
    change ((if i%5=a%5 then (1:ℤ) else 0) - (if i%5=b%5 then 1 else 0)).natAbs ≤ _
    unfold t
    split <;> split <;> decide
  have ht : (∑ i ∈ range (n+1), t i) = (2*n+4)/5 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hh := (Fib743.reference_explicit n).2.2
    simp only [card_eq_sum_ones,sum_filter] at hh
    simpa only [t, a, b, sum_add_distrib] using hh
  rw [← ht, Fib743.fold_range]
  apply sum_le_sum
  intro k hk
  by_cases hc : 2*k=n
  · simpa [ref,hc] using h k
  · simp only [ref,hc,↓reduceIte]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h k) (h (n-k)))

def changePair (w : ℕ → ℤ) (u v i : ℕ) : ℤ :=
  if i=u then -w i else if i=v then 0 else w i

theorem changePair_spec (n u v : ℕ) (w : ℕ → ℤ) (huv : u<v) (hv : v≤n/2)
    (hs : (w u).natAbs=1) (hop : w v = -w u) (hd : n.choose v = 2*n.choose u)
    (hc : cap n w) :
    cap n (changePair w u v) ∧ value n (changePair w u v)=value n w ∧
    cost n (changePair w u v)+1=cost n w := by
  have hne : u≠v := by omega
  have hu' : u∈range (n/2+1) := mem_range.mpr (by omega)
  have hv' : v∈range (n/2+1) := mem_range.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := hc i hi
    simp only [changePair]
    split <;> first | simpa | (split <;> simp_all)
  · have e (i : ℕ) :
        changePair w u v i * (n.choose i:ℤ) = w i * (n.choose i:ℤ) -
        (if i=u then 2*w u*(n.choose u:ℤ) else 0) -
        (if i=v then w v*(n.choose v:ℤ) else 0) := by
      by_cases hu : i=u
      · subst i; simp [changePair,hne]; ring
      · by_cases hv : i=v <;> simp [changePair,hu,hv,Ne.symm hne]
    have hd' : (n.choose v:ℤ) = 2*(n.choose u:ℤ) := by exact_mod_cast hd
    simp only [value,e,sum_sub_distrib]
    simp [hu',hv',hop,hd']
    ring
  · have e (i : ℕ) :
        (changePair w u v i).natAbs + (if i=v then 1 else 0) = (w i).natAbs := by
      by_cases hu : i=u
      · subst i; simp [changePair,hne]
      · by_cases hv : i=v <;> simp_all [changePair]
    have hsum := sum_congr (s₁:=range (n/2+1)) rfl (fun i _ => e i)
    simpa [cost,sum_add_distrib,hv'] using hsum

theorem adjacent_double (u : ℕ) : (3*u+2).choose (u+1) = 2*(3*u+2).choose u := by
  have h := Nat.choose_succ_right_eq (3*u+2) u
  have h' : 3*u+2-u=2*(u+1) := by omega
  rw [h'] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<u+1) (by linear_combination h)

theorem skip_double (n k : ℕ) (h : (n-k)*(n-(k+1))=2*(k+1)*(k+2)) :
    n.choose (k+2) = 2*n.choose k := by
  have e₁ := Nat.choose_succ_right_eq n k
  have e₂ := Nat.choose_succ_right_eq n (k+1)
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (k+1)*(k+2))
  calc
    n.choose (k+2)*((k+1)*(k+2)) = (n.choose (k+2)*(k+2))*(k+1) := by ring
    _ = (n.choose (k+1)*(n-(k+1)))*(k+1) := by rw [e₂]
    _ = (n.choose (k+1)*(k+1))*(n-(k+1)) := by ring
    _ = n.choose k*((n-k)*(n-(k+1))) := by rw [e₁]; ring
    _ = 2*n.choose k*((k+1)*(k+2)) := by rw [h]; ring

def classes (n : ℕ) := n%30=5 ∨ n%30=8 ∨ n%30=20 ∨ n%30=23

theorem adjacent_signs {n u : ℕ} (hn : n=3*u+2) (hr : classes n) :
    ((ref n u).natAbs=1 ∧ ref n (u+1)= -ref n u) := by
  unfold classes at hr
  unfold ref Sign
  rcases hr with h|h|h|h <;> simp (disch := omega) only [if_pos,if_neg] <;> decide

theorem save_one (n : ℕ) (hr : classes n) : Witness n ((2*n+4)/5-1) := by
  let u := (n-2)/3
  have hn : n=3*u+2 := by unfold u; unfold classes at hr; omega
  have hv : u+1≤n/2 := by omega
  obtain ⟨hs,hop⟩ := adjacent_signs hn hr
  have hd : n.choose (u+1)=2*n.choose u := by simpa only [← hn] using adjacent_double u
  obtain ⟨hc,he,hcost⟩ := changePair_spec n u (u+1) (ref n) (by omega) hv hs hop hd (ref_cap n)
  apply (Fib743.folded_iff n _ _).mp
  exact ⟨_,hc,he.trans (ref_value n),by have := ref_cost n; change cost n _ ≤ _; omega⟩

end PascalSavings
