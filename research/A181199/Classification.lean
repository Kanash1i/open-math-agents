import NetworkComponents

/-! Composable finite certificates for graph components, with arbitrary isolated axes. -/
namespace A181199.Networks
open MeasureTheory Set A181199.Paths

/-- Project the product probability cube onto the axes in an arbitrary injection. -/
theorem injective_axes {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f)
    (F : (Fin a → ℝ) → ℝ) :
    (∫ x, F (x ∘ f) ∂cubeMeasure b) = ∫ x, F x ∂cubeMeasure a := by
  classical
  let S := Set.range f
  let C := (Sᶜ : Set (Fin b))
  let e : Fin a ⊕ C ≃ Fin b :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl C)).trans (Equiv.Set.sumCompl S)
  let head (x : Fin a ⊕ C → ℝ) := F (x ∘ Sum.inl)
  have axes := A181199.ComponentMeasure.axes e head
  have spl := (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ C => unitMeasure)).integral_comp' head
  have m := integral_prod_mul (μ := cubeMeasure a) (ν := Measure.pi (fun _ : C => unitMeasure))
    F (fun _ : C → ℝ => (1:ℝ))
  have one : (∫ _ : C → ℝ, (1:ℝ) ∂Measure.pi (fun _ : C => unitMeasure)) = 1 := by
    rw [integral_const]; simp
  have pair : (∫ z, F z.1 ∂(cubeMeasure a).prod (Measure.pi (fun _ : C => unitMeasure))) =
      ∫ x, F x ∂cubeMeasure a := by simpa only [mul_one,one] using m
  exact axes.trans (spl.symm.trans pair)

theorem value_embedding {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f)
    (g : List (Arrow a)) (n : ℕ) : value n (g.map (Arrow.relabel f)) = value n g := by
  simp only [value,weight_relabel]
  exact injective_axes f hf _

structure Piece where
  dim : ℕ
  graph : List (Arrow dim)
  deriving Repr

/-- Consecutive coordinate blocks in list order, including components with no variables. -/
def pack : List Piece → Piece
  | [] => ⟨0, []⟩
  | c :: cs =>
    let rest := pack cs
    ⟨c.dim + rest.dim, disjointUnion c.graph rest.graph⟩

theorem value_pack (parts : List Piece) (n : ℕ) :
    value n (pack parts).graph = (parts.map (fun c => value n c.graph)).prod := by
  induction parts with
  | nil =>
    change (∫ _ : Fin 0 → ℝ, (1:ℝ) ∂cubeMeasure 0) = 1
    rw [integral_const]; simp
  | cons c cs ih => simp only [pack,value_disjointUnion,List.map_cons,List.prod_cons,ih]

/-- Verifiable component certificate. The injection can omit isolated axes, and the arrow
permutation checks multiplicities, directions, both pins and affine powers. -/
theorem classify {d : ℕ} (parts : List Piece) (f : Fin (pack parts).dim → Fin d)
    (hinj : Function.Injective f) (g : List (Arrow d))
    (hgraph : g.Perm ((pack parts).graph.map (Arrow.relabel f))) (n : ℕ) :
    value n g = (parts.map (fun c => value n c.graph)).prod :=
  (value_perm n hgraph).trans ((value_embedding f hinj (pack parts).graph n).trans (value_pack parts n))

end A181199.Networks
