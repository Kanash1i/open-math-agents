import Mathlib

/-! A finite nonvanishing test for the period-five difference recurrence. -/
namespace A399743.Periodic

def StepRec (D : ℕ → ℝ) : Prop :=
  ∀ t, D (t+3) = 1147 * D (t+2) - 125953 * D (t+1) + 1024 * D t

theorem recurrence_zero {D : ℕ → ℝ} (rec : StepRec D)
    (h0 : D 0=0) (h1 : D 1=0) (h2 : D 2=0) : ∀ t, D t=0 := by
  have H (t : ℕ) : D t=0 ∧ D (t+1)=0 ∧ D (t+2)=0 := by
    induction t with
    | zero => exact ⟨h0,h1,h2⟩
    | succ t ih => exact ⟨ih.2.1,ih.2.2,by simpa [ih.1,ih.2.1,ih.2.2] using rec t⟩
  exact fun t => (H t).1

private theorem recurrence_pos {D : ℕ → ℝ} (rec : StepRec D)
    (ha : 0<D 1) (hb : D 1≤D 2) (hc : 0≤D 3-123*D 2+D 1) :
    ∀ t, 0<D (t+1) := by
  let U := fun t => D (t+2) - 123 * D (t+1) + D t
  have next (t : ℕ) : U (t+1) = 1024 * U t := by
    unfold U; rw [show t+1+2=t+3 by omega,rec t]; ring
  have H (t : ℕ) : 0<D (t+1) ∧ D (t+1) ≤ D (t+2) ∧ 0≤U (t+1) := by
    induction t with
    | zero => exact ⟨ha,hb,hc⟩
    | succ t ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      refine ⟨lt_of_lt_of_le h1 h2,?_,?_⟩
      · change 0 ≤ D (t+3)-123*D (t+2)+D (t+1) at h3
        change D (t+2) ≤ D (t+3)
        linarith
      · rw [next (t+1)]; positivity
  exact fun t => (H t).1

theorem recurrence_misses_after_first {D : ℕ → ℝ} (rec : StepRec D)
    (sign : (0<D 1 ∧ D 1≤D 2 ∧ 0≤D 3-123*D 2+D 1) ∨
            (D 1<0 ∧ D 2≤D 1 ∧ D 3-123*D 2+D 1≤0)) :
    ∀ t, D (t+1) ≠ 0 := by
  rcases sign with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact fun t => (recurrence_pos rec a b c t).ne'
  · have rec' : StepRec (fun t => -D t) := by
      intro t
      dsimp
      rw [rec t]
      ring
    have pos := recurrence_pos rec' (by simpa using a) (by simpa using b) (by linarith)
    exact fun t => (neg_pos.mp (pos t)).ne

end A399743.Periodic
