import FiveStep
import FiveSignsData
import PhaseRecurrence

/-! Above the last possible accidental row, one hit by a period-five signed
word already determines the entire corresponding phase. -/
namespace A399743.Periodic

private theorem five_phase_rec (w : ZMod 5 → ℝ) (r : ℕ) :
    StepRec (fun t => fiveError w (r+10*t)) := by
  intro t
  simpa only [Nat.mul_add,Nat.reduceMul,←Nat.add_assoc] using five_step w (r+10*t)

/-- Each of the ten phases is either entirely successful or has no success
past its first member. An isolated first success must have row number ≤5. -/
theorem ternary_phase (w : ZMod 5 → Fin 3) (r : ℕ) (hr : 1≤r) (hr' : r≤10) :
    (∀ t : ℕ, fiveError (signedWeight w) (r+10*t)=0) ∨
    ((r≤5 ∨ fiveError (signedWeight w) r ≠ 0) ∧
      ∀ t : ℕ, fiveError (signedWeight w) (r+10*(t+1)) ≠ 0) := by
  have hrec := five_phase_rec (signedWeight w) r
  obtain ⟨z0,z1,z2⟩ | ⟨hf,hs⟩ := five_signs_data w r hr hr'
  · exact Or.inl (recurrence_zero hrec z0 z1 z2)
  · exact Or.inr ⟨by simpa using hf,recurrence_misses_after_first hrec hs⟩

/-- For signed words of period five, one positive hit at n≥6 guarantees
all positive hits in its modulo-ten class. -/
theorem ternary_single_hit (w : ZMod 5 → Fin 3) {n : ℕ} (hn : 6≤n)
    (hit : weightedRow (signedWeight w) n=(Nat.fib n:ℝ)) (m : ℕ) (hm : 0 < m)
    (congruent : m ≡ n [MOD 10]) : weightedRow (signedWeight w) m=(Nat.fib m:ℝ) := by
  let r := (n-1)%10+1
  let t := (n-1)/10
  let u := (m-1)/10
  have hr : 1≤r := by dsimp [r]; omega
  have hr' : r≤10 := by dsimp [r]; omega
  have en : n = r+10*t := by dsimp [r,t]; omega
  have em : m = r+10*u := by
    change m%10=n%10 at congruent
    dsimp [r,u]; omega
  have hz : fiveError (signedWeight w) (r+10*t)=0 := by rw [←en,fiveError,hit,sub_self]
  obtain hall | ⟨hf,hs⟩ := ternary_phase w r hr hr'
  · apply sub_eq_zero.mp
    change fiveError (signedWeight w) m=0
    rw [em]; exact hall u
  · exfalso
    cases ht : t with
    | zero =>
      have nr : n=r := by simpa [ht] using en
      have hz' : fiveError (signedWeight w) r=0 := by simpa [ht] using hz
      rcases hf with small | miss
      · omega
      · exact miss hz'
    | succ j => exact hs j (by simpa [ht] using hz)

/-- The ten checks in rows 6 through 15 decide every row from 6 onward.
Together with rows 1 through 5 this classifies all positive rows. -/
theorem ternary_fifteen_tests (w : ZMod 5 → Fin 3) (n : ℕ) (hn : 6≤n) :
    (weightedRow (signedWeight w) n = (Nat.fib n:ℝ)) ↔
    (weightedRow (signedWeight w) (6+(n-6)%10) = (Nat.fib (6+(n-6)%10):ℝ)) := by
  have hc : 6+(n-6)%10 ≡ n [MOD 10] := by change (6+(n-6)%10)%10=n%10; omega
  constructor
  · intro h
    exact ternary_single_hit w hn h _ (by omega) hc
  · intro h
    exact ternary_single_hit w (by omega) h n (by omega) hc.symm

#print axioms ternary_fifteen_tests
#print axioms ternary_phase
#print axioms ternary_single_hit
end A399743.Periodic
