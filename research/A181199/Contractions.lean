import Networks

/-! Integrating out a free endpoint or an intermediate comparison inside a
Volterra graph. The integral identity holds in every cube dimension and for
every width parameter. -/
namespace A181199.Networks
open A181199.Paths A181199.Volterra A181199.FreeEndpoints MeasureTheory Set

def incPower (p : Power) := Power.mk p.slope (p.offset+1)
@[simp] theorem incPower_val (p : Power) (n : ℕ) : (incPower p).val n = p.val n+1 := by
  simp [incPower,Power.val,Nat.add_assoc]

private theorem node_fixed {d : ℕ} (v : Fin (d+1)) {a : Node (d+1)} (ha : a ≠ .var v)
    (h : Fin d → ℝ) (z : ℝ) :
    a.eval (v.insertNth z h) = a.eval (v.insertNth 0 h) := by
  cases a with
  | low | high => rfl
  | var j =>
    cases j using v.succAboveCases with
    | x => exact (ha rfl).elim
    | p j => simp [Node.eval]

def Avoids {d : ℕ} (g : List (Arrow d)) (v : Fin d) : Prop :=
  ∀ e ∈ g, e.src ≠ .var v ∧ e.dst ≠ .var v

instance {d : ℕ} (g : List (Arrow d)) (v : Fin d) : Decidable (Avoids g v) :=
  inferInstanceAs (Decidable (∀ e ∈ g, e.src ≠ .var v ∧ e.dst ≠ .var v))

private theorem rest_fixed {d : ℕ} (v : Fin (d+1)) {g : List (Arrow (d+1))}
    (avoid : Avoids g v) (h : Fin d → ℝ) (z : ℝ) :
    weight n g (v.insertNth z h) = weight n g (v.insertNth 0 h) := by
  unfold weight
  congr 1
  apply List.map_congr_left
  intro e he
  dsimp only [Arrow.eval]
  rw [node_fixed v (avoid _ he).1 h z,node_fixed v (avoid _ he).2 h z]

private theorem inserted_unit {d : ℕ} (v : Fin (d+1)) {x : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (j : Fin (d+1)) :
    (v.insertNth (α:=fun _ => ℝ) 0 x) j ∈ Icc 0 1 := by
  cases j using v.succAboveCases with
  | x => simp
  | p j => simpa using hx j

private theorem unit_chain {p q : ℕ} (zero : p=0 ∨ q=0) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ u, kernel p a u * kernel q u b ∂unitMeasure) = kernel (p+q+1) a b := by
  have full : (∫ u in Ioc (0:ℝ) 1, kernel p a u * kernel q u b) =
      ∫ u, kernel p a u * kernel q u b := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_cases h₁ : a<u
    · have h₂ : ¬ u<b := fun h => hu ⟨ha.1.trans_lt h₁,h.le.trans hb.2⟩
      simp [kernel,h₂]
    · simp [kernel,h₁]
  rw [unitMeasure,full]
  rcases zero with rfl|rfl
  · simpa using convolution_left q a b
  · simpa using convolution_right p a b

/-- Suppress an internal vertex traversed by one incoming and one outgoing
edge when either exponent is zero. All other edges can remain arbitrary. -/
theorem contract_chain {d : ℕ} (v : Fin (d+1)) (a b : Node (d+1)) (p q : Power)
    (g : List (Arrow (d+1))) (ha : a ≠ .var v) (hb : b ≠ .var v)
    (avoid : Avoids g v) (n : ℕ) (zero : p.val n = 0 ∨ q.val n = 0) :
    value n (⟨a,.var v,p⟩ :: ⟨.var v,b,q⟩ :: g) =
    value n (⟨a,b,⟨p.slope+q.slope,p.offset+q.offset+1⟩⟩ :: g) := by
  unfold value
  rw [cube_slice v _ (weight_integrable _ _),cube_slice v _ (weight_integrable _ _)]
  apply integral_congr_ae
  filter_upwards [cube_in_unit d] with x hx
  let w := v.insertNth (α:=fun _ => ℝ) 0 x
  have inner (t : ℝ) : weight n (⟨a,.var v,p⟩ :: ⟨.var v,b,q⟩ :: g) (v.insertNth t x) =
      (kernel (p.val n) (a.eval w) t * kernel (q.val n) t (b.eval w))*weight n g w := by
    change kernel (p.val n) (a.eval (v.insertNth t x)) (v.insertNth (α:=fun _ => ℝ) t x v) *
      (kernel (q.val n) (v.insertNth (α:=fun _ => ℝ) t x v) (b.eval (v.insertNth t x)) *
        weight n g (v.insertNth t x)) = _
    simp only [Fin.insertNth_apply_same]
    rw [node_fixed v ha x t,node_fixed v hb x t,rest_fixed v avoid x t,mul_assoc]
  have outer (t : ℝ) :
      weight n (⟨a,b,⟨p.slope+q.slope,p.offset+q.offset+1⟩⟩ :: g) (v.insertNth t x) =
      kernel (p.val n+q.val n+1) (a.eval w) (b.eval w)*weight n g w := by
    change kernel ((Power.mk (p.slope+q.slope) (p.offset+q.offset+1)).val n)
      (a.eval (v.insertNth t x)) (b.eval (v.insertNth t x)) * weight n g (v.insertNth t x) = _
    rw [node_fixed v ha x t,node_fixed v hb x t,rest_fixed v avoid x t]
    congr 2
    simp [Power.val,Nat.add_mul]
    omega
  simp_rw [inner,outer]
  rw [integral_mul_const,unit_chain zero (a.in_unit (inserted_unit v hx)) (b.in_unit (inserted_unit v hx))]
  simp [w]

/-- Integrating a free first edge fixes its source at zero. -/
theorem contract_source {d : ℕ} (v : Fin (d+1)) (b : Node (d+1)) (p : Power)
    (g : List (Arrow (d+1))) (hb : b ≠ .var v) (avoid : Avoids g v) (n : ℕ) :
    value n (⟨.var v,b,p⟩::g) = value n (⟨.low,b,incPower p⟩::g) := by
  unfold value
  rw [cube_slice v _ (weight_integrable _ _),cube_slice v _ (weight_integrable _ _)]
  apply integral_congr_ae
  filter_upwards [cube_in_unit d] with x hx
  let w := v.insertNth (α:=fun _ => ℝ) 0 x
  have e (z : ℝ) : weight n (⟨.var v,b,p⟩::g) (v.insertNth z x) =
      kernel (p.val n) z (b.eval w)*weight n g w := by
    change kernel (p.val n) (v.insertNth (α:=fun _ => ℝ) z x v) (b.eval (v.insertNth z x)) * weight n g (v.insertNth z x) = _
    simp only [Fin.insertNth_apply_same]
    rw [node_fixed v hb x z,rest_fixed v avoid x z]
  have f (z : ℝ) : weight n (⟨.low,b,incPower p⟩::g) (v.insertNth z x) =
      kernel (p.val n+1) 0 (b.eval w)*weight n g w := by
    change kernel ((incPower p).val n) 0 (b.eval (v.insertNth z x)) * weight n g (v.insertNth z x) = _
    rw [node_fixed v hb x z,rest_fixed v avoid x z,incPower_val]
  simp_rw [e,f]
  rw [integral_mul_const,unitMeasure,setIntegral_congr_set Ioc_ae_eq_Icc,
    free_start _ (b.in_unit (inserted_unit v hx))]
  simp [w]

/-- Integrating a free last edge fixes its target at one. -/
theorem contract_sink {d : ℕ} (v : Fin (d+1)) (a : Node (d+1)) (p : Power)
    (g : List (Arrow (d+1))) (ha : a ≠ .var v) (avoid : Avoids g v) (n : ℕ) :
    value n (⟨a,.var v,p⟩::g) = value n (⟨a,.high,incPower p⟩::g) := by
  unfold value
  rw [cube_slice v _ (weight_integrable _ _),cube_slice v _ (weight_integrable _ _)]
  apply integral_congr_ae
  filter_upwards [cube_in_unit d] with x hx
  let w := v.insertNth (α:=fun _ => ℝ) 0 x
  have e (z : ℝ) : weight n (⟨a,.var v,p⟩::g) (v.insertNth z x) =
      kernel (p.val n) (a.eval w) z*weight n g w := by
    change kernel (p.val n) (a.eval (v.insertNth z x)) (v.insertNth (α:=fun _ => ℝ) z x v) * weight n g (v.insertNth z x) = _
    simp only [Fin.insertNth_apply_same]
    rw [node_fixed v ha x z,rest_fixed v avoid x z]
  have f (z : ℝ) : weight n (⟨a,.high,incPower p⟩::g) (v.insertNth z x) =
      kernel (p.val n+1) (a.eval w) 1*weight n g w := by
    change kernel ((incPower p).val n) (a.eval (v.insertNth z x)) 1 * weight n g (v.insertNth z x) = _
    rw [node_fixed v ha x z,rest_fixed v avoid x z,incPower_val]
  simp_rw [e,f]
  rw [integral_mul_const,unitMeasure,setIntegral_congr_set Ioc_ae_eq_Icc,
    free_end _ (a.in_unit (inserted_unit v hx))]
  simp [w]

#print axioms contract_chain
#print axioms contract_source
#print axioms contract_sink
end A181199.Networks
