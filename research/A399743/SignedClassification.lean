import TernaryFive
import FiveSignsData

/-! Classification of the 243 signed words of period five by their late Fibonacci hits. -/
namespace A399743.Periodic
open Finset

/-- In the encoding 0,1,2 for −1,0,+1 there is one positive and one negative position. -/
def oneEach (w : ZMod 5 → Fin 3) : Prop :=
  (univ.filter (fun i => w i=2)).card=1 ∧ (univ.filter (fun i => w i=0)).card=1

instance (w : ZMod 5 → Fin 3) : Decidable (oneEach w) := inferInstanceAs (Decidable (_ ∧ _))

private def intHit (w : ZMod 5 → Fin 3) (n : ℕ) : Prop :=
  (∑ k ∈ range (n+1), (Nat.fast_choose n k:ℤ)*(((w (k:ZMod 5)).val:ℤ)-1)) = (n.fib:ℤ)

private instance (w : ZMod 5 → Fin 3) (n : ℕ) : Decidable (intHit w n) :=
  inferInstanceAs (Decidable (_ = (_:ℤ)))

private theorem hit_iff (w : ZMod 5 → Fin 3) (n : ℕ) :
    weightedRow (signedWeight w) n=(n.fib:ℝ) ↔ intHit w n := by
  unfold weightedRow signedWeight intHit
  simp only [← Nat.choose_eq_fast_choose]
  exact_mod_cast (Iff.rfl : (∑ k ∈ range (n+1), (n.choose k:ℤ)*(((w (k:ZMod 5)).val:ℤ)-1))=(n.fib:ℤ) ↔ _)

private def Samples (w : ZMod 5 → Fin 3) : Prop :=
  ((∃ i : Fin 10, intHit w (6+i.val)) ↔ oneEach w) ∧
   (oneEach w → (∃! i : Fin 5, intHit w (6+2*i.val)) ∧ (∃! i : Fin 5, intHit w (7+2*i.val)))

private def samplesDec (w : ZMod 5 → Fin 3) : Decidable (Samples w) := by
  unfold Samples ExistsUnique
  infer_instance

private instance (a b c d e : Fin 3) : Decidable (Samples ![a,b,c,d,e]) := samplesDec ![a,b,c,d,e]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem samples_digits : ∀ (a b c d e : Fin 3), Samples ![a,b,c,d,e] := by decide +kernel

private theorem all_samples (w : ZMod 5 → Fin 3) : Samples w := by
  have h : w= ![w 0,w 1,w 2,w 3,w 4] := by funext i; fin_cases i <;> rfl
  exact h ▸ samples_digits (w 0) (w 1) (w 2) (w 3) (w 4)

/-- A signed period-five word hits a Fibonacci number at some row n≥6 precisely
when it has a single positive entry and a single negative entry. -/
theorem late_hit_iff_one_each (w : ZMod 5 → Fin 3) :
    (∃ n : ℕ, 6 ≤ n ∧ weightedRow (signedWeight w) n=(n.fib:ℝ)) ↔ oneEach w := by
  have check := (all_samples w).1
  constructor
  · rintro ⟨n,hn,h⟩
    exact check.mp ⟨⟨(n-6)%10, Nat.mod_lt _ (by decide)⟩,
      (hit_iff w _).mp ((ternary_fifteen_tests w n hn).mp h)⟩
  · intro h
    obtain ⟨i,hit⟩ := check.mpr h
    exact ⟨6+i.val, by omega, (hit_iff w _).mpr hit⟩

/-- Every positive row congruent to r modulo ten is a hit. -/
def permanentPhase (w : ZMod 5 → Fin 3) (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≡ r [MOD 10] → weightedRow (signedWeight w) n=(n.fib:ℝ)

private theorem permanent_iff (w : ZMod 5 → Fin 3) {n : ℕ} (hn : 6 ≤ n) :
    permanentPhase w n ↔ intHit w n := by
  constructor
  · exact fun h => (hit_iff w n).mp (h n (by omega) (Nat.ModEq.refl _))
  · exact fun h => ternary_single_hit w hn ((hit_iff w n).mpr h)

/-- Such a word has exactly one successful even phase and one successful odd phase.
The representatives 6+2i and 7+2i span the ten residues modulo ten. -/
theorem unique_even_odd_phases (w : ZMod 5 → Fin 3) (h : oneEach w) :
    (∃! i : Fin 5, permanentPhase w (6+2*i.val)) ∧
    (∃! i : Fin 5, permanentPhase w (7+2*i.val)) := by
  obtain ⟨ev,od⟩ := (all_samples w).2 h
  have e (i : Fin 5) : permanentPhase w (6+2*i.val) ↔ intHit w (6+2*i.val) := permanent_iff w (by omega)
  have o (i : Fin 5) : permanentPhase w (7+2*i.val) ↔ intHit w (7+2*i.val) := permanent_iff w (by omega)
  simpa only [e,o] using And.intro ev od

#print axioms late_hit_iff_one_each
#print axioms unique_even_odd_phases
end A399743.Periodic
