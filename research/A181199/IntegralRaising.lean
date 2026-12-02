import CubeSlice

/-! Section 3 for genuine pinned path integrals on the unit cube. -/
namespace A181199.Paths
open MeasureTheory Set Finset

noncomputable def pathIntegral (r : ℕ) (p : ℕ → ℕ) (b : ℝ) : ℝ :=
  ∫ x, pathWeight (r+1) p (vertex b x) ∂cubeMeasure r

noncomputable def raisedIntegral (r : ℕ) (p : ℕ → ℕ) (b : ℝ) (i : ℕ) : ℝ :=
  ∫ x, raisedWeight (r+1) p (vertex b x) i ∂cubeMeasure r

/-- The raised edge integrand equals the ordinary path with exactly one exponent incremented. -/
theorem raisedIntegral_eq_update {r i : ℕ} (hi : i < r+1) (p : ℕ → ℕ) (b : ℝ) :
    raisedIntegral r p b i = pathIntegral r (Function.update p i (p i+1)) b := by
  unfold raisedIntegral pathIntegral
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  unfold raisedWeight pathWeight
  dsimp only
  rw [← (range (r+1)).mul_prod_erase _ (mem_range.mpr hi)]
  rw [Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- The original cube after pinning one interior coordinate to its extreme and
raising both incident edge exponents. It has one fewer integration variable. -/
noncomputable def boundaryIntegral (r : ℕ) (p : ℕ → ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  match r with
  | 0 => 0
  | n+1 => if h : j < n+1 then
      ∫ y, splitWeight (n+2) j p (vertex b ((⟨j,h⟩ : Fin (n+1)).insertNth 0 y)) ∂cubeMeasure n
    else 0

private theorem vertex_unit {r : ℕ} {b : ℝ} (hb : b ∈ Set.Icc 0 1) {x : Fin r → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (i : ℕ) : vertex b x i ∈ Set.Icc 0 1 := by
  unfold vertex
  split
  · simp
  · split
    · exact hx _
    · exact hb

theorem adjacent_integrals {r j : ℕ} (hj : j+1 < r+1) (p : ℕ → ℕ) {b : ℝ}
    (hb : b ∈ Set.Icc 0 1) :
    raisedIntegral r p b j + raisedIntegral r p b (j+1) = boundaryIntegral r p b j := by
  cases r with
  | zero => omega
  | succ n =>
    let i : Fin (n+1) := ⟨j,by omega⟩
    have hint (k : ℕ) : Integrable (fun x : Fin (n+1) → ℝ =>
        raisedWeight (n+2) p (vertex b x) k) (cubeMeasure (n+1)) :=
      raised_integrable_on_unit _ _ _ _ (fun h => vertex_measurable _ h _) (vertex_in_unit _ hb) k
    unfold raisedIntegral boundaryIntegral
    simp only [show j < n+1 by omega, dite_true]
    rw [←integral_add (hint j) (hint (j+1)),cube_slice i (fun x => raisedWeight (n+2) p (vertex b x) j + raisedWeight (n+2) p (vertex b x) (j+1)) ((hint j).add (hint (j+1)))]
    apply integral_congr_ae
    filter_upwards [cube_in_unit n] with y hy
    have all0 : ∀ h : Fin (n+1), (i.insertNth (α := fun _ => ℝ) (0:ℝ) y) h ∈ Set.Icc 0 1 := by
      rw [i.forall_iff_succAbove]
      simp [hy]
    let t := vertex b (i.insertNth (0:ℝ) y)
    have replace (z : ℝ) : vertex b (i.insertNth z y) = Function.update t (j+1) z := by
      simpa only [t,Fin.update_insertNth] using vertex_update i b z (i.insertNth (0:ℝ) y)
    have he := slice_turn hj p t (vertex_unit hb all0 j) (vertex_unit hb all0 (j+2))
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at he
    simp only [replace]
    exact he

theorem weighted_integrals (r : ℕ) (p : ℕ → ℕ) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    ∑ i ∈ range (r+1), (p i+1:ℝ) * ((-1:ℝ)^i * raisedIntegral r p b i) =
      b * pathIntegral r p b :=
  unit_path_weighted (cubeMeasure r) _ p (vertex b) b (fun j => vertex_measurable _ j _)
    (vertex_in_unit _ hb) (Filter.Eventually.of_forall (vertex_endpoints r b))

/-- The complete raise formula with actual integrals in every term. The boundary
term is an integral on the lower-dimensional cube with both incident powers raised. -/
theorem integral_raising (r : ℕ) (p : ℕ → ℕ) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    {i : ℕ} (hi : i < r+1) :
    let w := fun h => (p h+1:ℝ)
    let D := ∑ h ∈ range (r+1), w h
    raisedIntegral r p b i = (-1:ℝ)^i * ((b/D)*pathIntegral r p b -
      ∑ j ∈ range r, ((if j < i then 1 else 0) -
        (∑ h ∈ range (r+1), if j < h then w h else 0) / D) *
        ((-1)^j*boundaryIntegral r p b j)) := by
  apply pinned_raising (l := r+1) (fun h => (p h+1:ℝ)) (raisedIntegral r p b)
    (boundaryIntegral r p b) b (pathIntegral r p b) (weighted_integrals r p hb) _ _ hi
  · intro j hj
    rw [pow_succ]
    linear_combination -((-1:ℝ)^j) * adjacent_integrals hj p hb
  · have le : (p 0+1:ℝ) ≤ ∑ h ∈ range (r+1), (p h+1:ℝ) :=
      single_le_sum (f := fun h => (p h+1:ℝ)) (fun a _ => by positivity) (mem_range.mpr (Nat.zero_lt_succ r))
    have pos : 0 < (p 0+1:ℝ) := by positivity
    linarith

theorem path_integral_raising (r : ℕ) (p : ℕ → ℕ) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    {i : ℕ} (hi : i < r+1) :
    let w := fun h => (p h+1:ℝ)
    let D := ∑ h ∈ range (r+1), w h
    pathIntegral r (Function.update p i (p i+1)) b = (-1:ℝ)^i * ((b/D)*pathIntegral r p b -
      ∑ j ∈ range r, ((if j < i then 1 else 0) -
        (∑ h ∈ range (r+1), if j < h then w h else 0) / D) *
        ((-1)^j*boundaryIntegral r p b j)) := by
  rw [← raisedIntegral_eq_update hi]
  exact integral_raising r p hb hi

#print axioms path_integral_raising
#print axioms adjacent_integrals
#print axioms integral_raising
end A181199.Paths
