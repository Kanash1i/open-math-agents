import OrderVolume

/-! The odd-dimensional matching expansion at heights three and five.
The last, dummy vertex has upper entries equal to one. -/
namespace A181199.EndpointSigns

def cmp {α : Type*} [LinearOrder α] (x y : α) : ℤ := if x<y then 1 else -1

def triple {α : Type*} [LinearOrder α] (a b c : α) : ℤ :=
  cmp b c - cmp a c + cmp a b

def four {α : Type*} [LinearOrder α] (a b c d : α) : ℤ :=
  cmp a b * cmp c d - cmp a c * cmp b d + cmp a d * cmp b c

def five {α : Type*} [LinearOrder α] (a b c d e : α) : ℤ :=
  four b c d e - four a c d e + four a b d e - four a b c e + four a b c d

private def pairs3 {α : Type*} [LinearOrder α] (a b c : α) := cmp a b * cmp a c * cmp b c
private def pairs5 {α : Type*} [LinearOrder α] (a b c d e : α) :=
  pairs3 a b c * cmp a d * cmp a e * cmp b d * cmp b e * cmp c d * cmp c e * cmp d e

private theorem finite3 : ∀ a b c : Fin 3, triple a b c = pairs3 a b c := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem finite5 : ∀ a b c d e : Fin 5, five a b c d e = pairs5 a b c d e := by decide

private theorem sign_as_product {n : ℕ} (s : Equiv.Perm (Fin n)) :
    (s.sign : ℤ) = ∏ i, ∏ j ∈ Finset.Ioi i, cmp (s i) (s j) := by
  rw [s.sign_eq_prod_prod_Ioi]
  simp [Units.coe_prod, cmp, apply_ite Units.val]

private theorem upper {n : ℕ} (i : Fin n) :
    Finset.Ioi i = Finset.univ.filter (fun j => i<j) := by ext j; simp

/-- The explicit three-term expansion has the sign of the coordinate ordering. -/
theorem three_in_chamber {x : Fin 3 → ℝ} {s : Equiv.Perm (Fin 3)}
    (h : x ∈ OrderVolume.chamber s) :
    triple (x 0) (x 1) (x 2) = (s.sign : ℤ) := by
  have trans (i j : Fin 3) : cmp (x i) (x j) = cmp (s i) (s j) := by
    simp [cmp,OrderVolume.chamber_order h]
  rw [sign_as_product]
  simp only [triple,trans]
  change triple (s 0) (s 1) (s 2) = _
  rw [finite3]
  simp [Fin.prod_univ_succ, upper, Finset.prod_filter, pairs3]

/-- The fifteen signed matchings at five rows give the sign of the coordinate ordering. -/
theorem five_in_chamber {x : Fin 5 → ℝ} {s : Equiv.Perm (Fin 5)}
    (h : x ∈ OrderVolume.chamber s) :
    five (x 0) (x 1) (x 2) (x 3) (x 4) = (s.sign : ℤ) := by
  have trans (i j : Fin 5) : cmp (x i) (x j) = cmp (s i) (s j) := by
    simp [cmp,OrderVolume.chamber_order h]
  rw [sign_as_product]
  simp only [five, four,trans]
  change five (s 0) (s 1) (s 2) (s 3) (s 4) = _
  rw [finite5]
  simp [Fin.prod_univ_succ, upper, Finset.prod_filter, pairs3, pairs5]
  ring

#print axioms three_in_chamber
#print axioms five_in_chamber
end A181199.EndpointSigns
