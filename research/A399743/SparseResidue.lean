import PeriodicSpectrum
import Reference

/-! A sparse fixed periodic template cannot equal the Fibonacci sequence identically on any
positive 2L residue class. The eventual obstruction comes from the public fixed-period mass theorem. -/
namespace A399743.Periodic

open Finset Filter
variable {L : ℕ} [NeZero L]

def signedWeight (w : ZMod L → Fin 3) (i : ZMod L) : ℝ := ((w i).val:ℝ)-1

def support (w : ZMod L → Fin 3) : ℕ := (univ.filter (fun i => w i ≠ 1)).card

private theorem magnitude (i : Fin 3) :
    |(i.val:ℝ)-1| = if i ≠ 1 then 1 else 0 := by fin_cases i <;> norm_num

theorem block_mass (w : ZMod L → Fin 3) (b : ℕ) :
    (∑ k ∈ range (b*L), |signedWeight w k|) = b*(support w : ℝ) := by
  classical
  have eval (i : Fin L) : ZMod.finEquiv L i = (i.val : ZMod L) := by
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ L => exact (ZMod.natCast_zmod_val (n:=L+1) (show ZMod (L+1) from i)).symm
  have base : (∑ k ∈ range L, |signedWeight w k|) = (support w:ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => |signedWeight w k|) L]
    have h := (ZMod.finEquiv L).toEquiv.sum_comp (fun i => |signedWeight w i|)
    trans ∑ i : Fin L, |signedWeight w ((ZMod.finEquiv L) i)|
    · apply sum_congr rfl
      intro i _
      rw [eval i]
    rw [show (∑ i : Fin L, |signedWeight w ((ZMod.finEquiv L) i)|) = ∑ z : ZMod L, |signedWeight w z| from h]
    simp only [signedWeight,magnitude,support,Finset.sum_boole]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    have shift (k : ℕ) : ((b*L+k : ℕ) : ZMod L) = (k:ZMod L) := by simp
    simp only [shift,base,Nat.cast_succ]; ring

/-- No fixed positive period with support density strictly below two fifths can match
Fibonacci in infinitely many rows. The common threshold need not be explicit. -/
theorem sparse_eventually_misses (w : ZMod L → Fin 3) (hw : 5*support w < 2*L) :
    ∀ᶠ n : ℕ in atTop, weightedRow (signedWeight w) n ≠ Nat.fib n := by
  let c (_ : Unit) (k : ℤ) : ℝ := signedWeight w (k:ZMod L)
  have per (u : Unit) : Function.Periodic (c u) ((10*L : ℕ):ℤ) := by
    intro z
    simp [c]
  filter_upwards [Fib743.all_period_mass L (NeZero.pos _) c per] with n hn
  intro he
  have hrow : (∑ k ∈ range (n+1), (n.choose k:ℝ)*c () k) = Nat.fib n := by
    simpa [weightedRow,c] using he
  have hu := hn () hrow
  simp only [c,Int.cast_natCast] at hu
  rw [block_mass] at hu
  have hwR : 5*(support w : ℝ) < 2*(L:ℝ) := by exact_mod_cast hw
  norm_num at hu
  linarith

/-- Every positive progression r+2Lt has arbitrarily far nonmatching rows, so it
cannot be the identically matching branch of the finite-exception dichotomy. -/
theorem sparse_residue_miss (w : ZMod L → Fin 3) (hw : 5*support w < 2*L) (r T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ 0 < r+2*L*t ∧ weightedRow (signedWeight w) (r+2*L*t) ≠ Nat.fib (r+2*L*t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sparse_eventually_misses w hw)
  let t := N+T+1
  have pos : 0 < 2*L := Nat.mul_pos (by decide) (NeZero.pos _)
  have le : t ≤ 2*L*t := Nat.le_mul_of_pos_left t pos
  exact ⟨t,by dsimp [t]; omega,by dsimp [t] at le ⊢; omega, hN _ (by dsimp [t] at le ⊢; omega)⟩

end A399743.Periodic
