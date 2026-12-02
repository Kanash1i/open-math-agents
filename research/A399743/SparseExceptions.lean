import PeriodicExceptions
import SparseResidue

/-! Explicit finite exceptional-row bound for sparse periodic signed words.
The qualitative mass obstruction used in SparseResidue is due to @connoranderson. -/
namespace A399743.Periodic
open Finset

theorem sparse_card_bound {L : ℕ} [NeZero L] (h5 : 5∣L) (w : ZMod L → Fin 3)
    (hs : 5*support w < 2*L) (Z : Finset ℕ)
    (hits : ∀ n ∈ Z, 0<n ∧ weightedRow (signedWeight w) n = Nat.fib n) :
    Z.card ≤ 2*L*((L+1)/2-1) := by
  classical
  have hL : 0<2*L := Nat.mul_pos (by decide) (NeZero.pos _)
  apply residue_count _ _ hL
  intro r hr
  by_contra! many
  let T := Z.filter (fun n => n%(2*L)=r)
  have many' : (L+1)/2 ≤ T.card := by dsimp [T]; omega
  have all := finite_test h5 (signedWeight w) r T (by
    intro n hn
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hn
    have hh := hits n hm
    exact ⟨hh.1,by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hd,hh.2⟩) many'
  obtain ⟨t,_,hp,miss⟩ := sparse_residue_miss w hs r 0
  apply miss (all _ hp ?_)
  simp [Nat.ModEq]

#print axioms sparse_card_bound
end A399743.Periodic
