import PeriodicCounts
import DifferenceSpectrum

/-! Explicit numbers of accidental hits of a periodic Pascal-row representation.
Positive row indices are used throughout. -/
namespace A399743.Periodic
open Finset

variable {L : ℕ} [NeZero L]

/-- Finite test when the Fibonacci frequencies occur. Any d=ceil(L/2) distinct
hits on one phase imply equality for every positive row of that phase. -/
theorem finite_test (h5 : 5∣L) (w : ZMod L → ℝ) (r : ℕ) (Z : Finset ℕ)
    (hits : ∀ n∈Z, 0<n ∧ n ≡ r [MOD 2*L] ∧ weightedRow w n = Nat.fib n)
    (many : (L+1)/2 ≤ Z.card) :
    ∀ n : ℕ, 0<n → n ≡ r [MOD 2*L] → weightedRow w n = Nat.fib n := by
  obtain ⟨c,pos,formula,_⟩ := difference_spectrum w r
  obtain hall | short := agree_class_or_short
    (Q := fun n => 0<n ∧ n ≡ r [MOD 2*L])
    (f := fun n => weightedRow w n - (Nat.fib n : ℝ)) pos
    (fun n ⟨hn,hr⟩ => formula n hn hr) Z
    (fun n hn => ⟨⟨(hits n hn).1,(hits n hn).2.1⟩,sub_eq_zero.mpr (hits n hn).2.2⟩)
  · exact fun n hn hr => sub_eq_zero.mp (hall n ⟨hn,hr⟩)
  · rw [diffSet_eq_of_dvd h5,freqSet_card] at short
    omega

/-- Without a factor of five in L, arbitrary real weights have finitely many
hits. The explicit bound is independent of the sizes of all weights. -/
theorem nonfive_card_bound (h5 : ¬5∣L) (w : ZMod L → ℝ) (Z : Finset ℕ)
    (hits : ∀ n∈Z, 0<n ∧ weightedRow w n=Nat.fib n) :
    Z.card ≤ 2*L*((L+1)/2+1) := by
  classical
  have hL : 0<2*L := Nat.mul_pos (by decide) (NeZero.pos _)
  apply residue_count _ _ hL
  intro r hr
  obtain ⟨c,pos,formula,nonzero⟩ := difference_spectrum w r
  have b := Fib743.ExpZeros.card_power_zeros_lt (diffSet L)
    (Z.filter (fun n => n%(2*L)=r)) c pos (nonzero h5) (by
      intro n hn
      have ⟨hz,hm⟩ := Finset.mem_filter.mp hn
      have hh := hits n hz
      have eqn : n ≡ r [MOD 2*L] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hm
      rw [←formula n hh.1 eqn,hh.2,sub_self])
  have total := diffSet_card_le L
  omega

#print axioms finite_test
#print axioms nonfive_card_bound
end A399743.Periodic
