import IntegralRaising

/-! The pinned boundary integral factors into independent left and right paths. -/
namespace A181199.Paths
open Finset MeasureTheory

def bump (j : ℕ) (p : ℕ → ℕ) (k : ℕ) := if k=j ∨ k=j+1 then p k+1 else p k

noncomputable def pin (j : ℕ) (t : ℕ → ℝ) := Function.update t (j+1) (cap j)

private theorem split_as_product {l j : ℕ} (hj : j+1 < l) (p : ℕ → ℕ) (t : ℕ → ℝ) :
    splitWeight l j p t = pathWeight l (bump j p) (pin j t) := by
  have hsucc : j+1 ∈ (range l).erase j := mem_erase.mpr ⟨by omega,mem_range.mpr hj⟩
  have rest : otherEdges l j (bump j p) (pin j t) = otherEdges l j p t := by
    apply prod_congr rfl
    intro h hh
    have h0 := (mem_erase.mp hh).1
    have h1 := (mem_erase.mp (mem_erase.mp hh).2).1
    simp [bump,pin,edge,h0,h1]
  change edge j (p j+1) (pin j t) * edge (j+1) (p (j+1)+1) (pin j t) * _ = _
  rw [←rest]
  unfold pathWeight
  rw [← (range l).mul_prod_erase _ (mem_range.mpr (show j<l by omega))]
  rw [← mul_prod_erase _ _ hsucc]
  simp only [bump,true_or,if_true,or_true,otherEdges]
  ring

def goesLeft {n : ℕ} (i : Fin (n+1)) (h : Fin n) : Prop := i.succAbove h < i

instance {n : ℕ} (i : Fin (n+1)) (h : Fin n) : Decidable (goesLeft i h) :=
  inferInstanceAs (Decidable (i.succAbove h < i))

def extend {ι : Type*} (q : ι → Prop) [DecidablePred q] (x : Subtype q → ℝ) (h : ι) :
    ℝ := if hc : q h then x ⟨h,hc⟩ else 0

noncomputable def attached {n : ℕ} (i : Fin (n+1)) (b : ℝ) (x : Fin n → ℝ) : ℕ → ℝ :=
  pin i.val (vertex b (i.insertNth 0 x))

private theorem inserted_left {n : ℕ} (i : Fin (n+1)) {x y : Fin n → ℝ}
    (eq : ∀ k, goesLeft i k → x k = y k) {h : Fin (n+1)} (hh : h < i) :
    i.insertNth (α := fun _ => ℝ) 0 x h = i.insertNth (α := fun _ => ℝ) 0 y h := by
  rcases i.eq_self_or_eq_succAbove h with z | ⟨k,rfl⟩
  · exact (ne_of_lt hh z).elim
  · simpa using eq k hh

private theorem inserted_right {n : ℕ} (i : Fin (n+1)) {x y : Fin n → ℝ}
    (eq : ∀ k, ¬goesLeft i k → x k = y k) {h : Fin (n+1)} (hh : i ≤ h) :
    i.insertNth (α := fun _ => ℝ) 0 x h = i.insertNth (α := fun _ => ℝ) 0 y h := by
  rcases i.eq_self_or_eq_succAbove h with rfl | ⟨k,rfl⟩
  · simp
  · simpa using eq k (not_lt.mpr hh)

private theorem attached_left {n : ℕ} (i : Fin (n+1)) (b : ℝ) {x y : Fin n → ℝ}
    (eq : ∀ k, goesLeft i k → x k = y k) {h : ℕ} (hh : h ≤ i.val+1) :
    attached i b x h = attached i b y h := by
  by_cases hpin : h = i.val+1
  · simp [attached,pin,hpin]
  · simp only [attached,pin,Function.update_of_ne hpin,vertex]
    split
    · rfl
    · split
      · apply inserted_left i eq; change h-1 < i.val; omega
      · rfl

private theorem attached_right {n : ℕ} (i : Fin (n+1)) (b : ℝ) {x y : Fin n → ℝ}
    (eq : ∀ k, ¬goesLeft i k → x k = y k) {h : ℕ} (hh : i.val+1 ≤ h) :
    attached i b x h = attached i b y h := by
  by_cases hpin : h = i.val+1
  · simp [attached,pin,hpin]
  · simp only [attached,pin,Function.update_of_ne hpin,vertex]
    split
    · rfl
    · split
      · apply inserted_right i eq; change i.val ≤ h-1; omega
      · rfl

/-- The left part uses the edges 0 through i; its right endpoint is pinned. -/
noncomputable def leftPiece {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ) (b : ℝ)
    (x : Subtype (goesLeft i) → ℝ) : ℝ :=
  ∏ k ∈ range (n+2) with k ≤ i.val,
    edge k (bump i.val p k) (attached i b (extend (goesLeft i) x))

/-- The right part uses the edges strictly past i; its left endpoint is pinned. -/
noncomputable def rightPiece {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ) (b : ℝ)
    (x : {k // ¬goesLeft i k} → ℝ) : ℝ :=
  ∏ k ∈ range (n+2) with ¬ k ≤ i.val,
    edge k (bump i.val p k) (attached i b (extend (fun k => ¬goesLeft i k) x))

private theorem point_split {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ) (b : ℝ) (x : Fin n → ℝ) :
    splitWeight (n+2) i.val p (vertex b (i.insertNth 0 x)) =
      leftPiece i p b (fun k => x k.val) * rightPiece i p b (fun k => x k.val) := by
  rw [split_as_product (by have := i.isLt; omega)]
  unfold pathWeight
  rw [←prod_filter_mul_prod_filter_not (range (n+2)) (fun k => k ≤ i.val)]
  congr 1
  · apply prod_congr rfl
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have a {h : ℕ} (hh : h ≤ i.val+1) := attached_left i b (x := x)
      (y := extend (goesLeft i) (fun k => x k.val)) (fun h hh => by simp [extend,hh]) hh
    change edge k _ (attached i b x) = edge k _ _
    simp only [edge,a (h := k) (by omega),a (h := k+1) (by omega)]
  · apply prod_congr rfl
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have a {h : ℕ} (hh : i.val+1 ≤ h) := attached_right i b (x := x)
      (y := extend (fun k => ¬goesLeft i k) (fun k => x k.val)) (fun h hh => by simp [extend,hh]) hh
    change edge k _ (attached i b x) = edge k _ _
    simp only [edge,a (h := k) (by omega),a (h := k+1) (by omega)]

/-- The boundary term is exactly the product of two shorter, separately integrated paths.
The complementary variable types are the surviving interior vertices on opposite sides. -/
theorem boundary_factor {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ) (b : ℝ) :
    boundaryIntegral (n+1) p b i.val =
    (∫ x, leftPiece i p b x ∂Measure.pi (fun _ => unitMeasure)) *
    (∫ y, rightPiece i p b y ∂Measure.pi (fun _ => unitMeasure)) := by
  unfold boundaryIntegral
  simp only [i.isLt,dite_true]
  simp_rw [point_split]
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (goesLeft i)
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => unitMeasure) (goesLeft i)
  exact (mp.integral_comp' (fun z => leftPiece i p b z.1 * rightPiece i p b z.2)).trans
    (integral_prod_mul _ _)

/-- Product of the two lower-dimensional boundary path integrals, as a function
of the internal vertex. Outside the range of internal vertices this is zero. -/
noncomputable def boundaryProduct (r : ℕ) (p : ℕ → ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  match r with
  | 0 => 0
  | n+1 => if hj : j < n+1 then
      let i : Fin (n+1) := ⟨j,hj⟩
      (∫ x, leftPiece i p b x ∂Measure.pi (fun _ => unitMeasure)) *
      (∫ y, rightPiece i p b y ∂Measure.pi (fun _ => unitMeasure))
    else 0

theorem boundaryIntegral_eq_product (r : ℕ) (p : ℕ → ℕ) (b : ℝ) (j : ℕ) :
    boundaryIntegral r p b j = boundaryProduct r p b j := by
  cases r with
  | zero => rfl
  | succ n =>
    by_cases h : j < n+1
    · simpa only [boundaryProduct,h,dite_true] using boundary_factor (⟨j,h⟩ : Fin (n+1)) p b
    · simp only [boundaryIntegral,boundaryProduct,h,dite_false]

/-- Full unit-cube raise formula with actual integrals and factored boundary terms. -/
theorem factored_path_raising (r : ℕ) (p : ℕ → ℕ) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    {i : ℕ} (hi : i < r+1) :
    let w := fun h => (p h+1:ℝ)
    let D := ∑ h ∈ range (r+1), w h
    pathIntegral r (Function.update p i (p i+1)) b = (-1:ℝ)^i * ((b/D)*pathIntegral r p b -
      ∑ j ∈ range r, ((if j < i then 1 else 0) -
        (∑ h ∈ range (r+1), if j < h then w h else 0) / D) *
        ((-1)^j*boundaryProduct r p b j)) := by
  simpa only [boundaryIntegral_eq_product] using path_integral_raising r p hb hi

#print axioms factored_path_raising
#print axioms boundary_factor
end A181199.Paths
