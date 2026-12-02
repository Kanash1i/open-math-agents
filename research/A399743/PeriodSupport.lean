import Mathlib

/-! The final support bound for an exact centered correlation with the Fibonacci mod-five filter. -/
namespace Fib743.PeriodSupport
open Finset

def bias (α β k : ZMod 5) : ℤ := (if k=α then 1 else 0) - (if k=β then 1 else 0)

def profile (α β r k : ZMod 5) : ℤ := bias α β k + bias α β (r-k)

/-- Neither same-sign residue is fixed by the centering reflection. Therefore the
reflected filter takes values only in {-1,0,1}. -/
theorem profile_unit : ∀ α β r k : ZMod 5, r ≠ α+α → r ≠ β+β →
    |profile α β r k| ≤ 1 := by decide +kernel

/-- Every occupied slot can contribute at most one to the centered correlation. -/
theorem correlation_le_support {M : ℕ} (w : Fin M → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (α β r : ZMod 5) (ha : r≠α+α) (hb : r≠β+β) :
    (∑ i, w i * (profile α β r i.val : ℝ)) ≤
      ((univ.filter (fun i => w i≠0)).card : ℝ) := by
  classical
  have bound (i : Fin M) : w i * (profile α β r i.val : ℝ) ≤ 1 := by
    have hp : |(profile α β r i.val : ℝ)| ≤ 1 := by
      exact_mod_cast profile_unit α β r i.val ha hb
    calc
      _ ≤ |w i * (profile α β r i.val : ℝ)| := le_abs_self _
      _ = |w i| * |(profile α β r i.val : ℝ)| := abs_mul .. 
      _ ≤ 1 := mul_le_one₀ (hw i) (abs_nonneg _) hp
  calc
    _ = ∑ i ∈ univ.filter (fun i => w i ≠ 0), w i * (profile α β r i.val : ℝ) := by
      symm
      apply sum_subset (filter_subset ..)
      intro i _ hi
      have hz : w i = 0 := by simpa using hi
      simp [hz]
    _ ≤ ∑ _i ∈ univ.filter (fun i => w i ≠ 0), (1:ℝ) := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

/-- An exact correlation of two fifths forces at least that fraction of occupied slots.
In applications the Fourier argument supplies the correlation at the given period. -/
theorem support_bound {M : ℕ} (w : Fin M → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (α β r : ZMod 5) (ha : r≠α+α) (hb : r≠β+β)
    (h : (∑ i, w i * (profile α β r i.val : ℝ)) = 2*(M:ℝ)/5) :
    2*M ≤ 5*(univ.filter (fun i => w i≠0)).card := by
  have b := correlation_le_support w hw α β r ha hb
  rw [h] at b
  exact_mod_cast (show 2*(M:ℝ) ≤ 5*((univ.filter (fun i => w i≠0)).card:ℝ) by linarith)

theorem even_center {M : ℕ} (w : Fin M → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (h : (∑ i, w i * (profile 1 2 0 i.val : ℝ)) = 2*(M:ℝ)/5) :
    2*M ≤ 5*(univ.filter (fun i => w i≠0)).card :=
  support_bound w hw 1 2 0 (by decide) (by decide) h

theorem odd_center {M : ℕ} (w : Fin M → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (h : (∑ i, w i * (profile 0 2 1 i.val : ℝ)) = 2*(M:ℝ)/5) :
    2*M ≤ 5*(univ.filter (fun i => w i≠0)).card :=
  support_bound w hw 0 2 1 (by decide) (by decide) h

/-- With integer slots, the exact equality also forces the period to be divisible by
five. No divisibility premise is needed for this implication. -/
theorem five_dvd_period {M : ℕ} (w : Fin M → ℤ) (α β r : ZMod 5)
    (h : (∑ i, (w i : ℝ) * (profile α β r i.val : ℝ)) = 2*(M:ℝ)/5) :
    5 ∣ M := by
  let S : ℤ := ∑ i, w i * profile α β r i.val
  have hR : 5 * (S:ℝ) = 2*(M:ℝ) := by
    push_cast [S]
    linarith
  have hZ : 5 * S = 2*(M:ℤ) := by exact_mod_cast hR
  omega

/-- Omitting the no-fixed-residue hypothesis permits a one-slot pattern of period five. -/
theorem fixed_residue_counterexample :
    let w (i : Fin 5) : ℤ := if i=1 then 1 else 0
    (∑ i, w i * profile 1 2 2 i.val) = 2 ∧
      (univ.filter (fun i => w i≠0)).card = 1 := by decide +kernel

end Fib743.PeriodSupport
