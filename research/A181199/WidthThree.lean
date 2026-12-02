import OMAStatements.S_oeis_a181199

/-! At width three the only four unordered pairs can be exchanged independently.
The numerical value 16 is published in OEIS A181199. This file proves it from
the official definition of valid fillings, without evaluating all 15! permutations. -/
namespace FiveRowWidthThree
open OMA.S_oeis_a181199

abbrev Bits := Fin 4 → Bool
abbrev Cell := Fin 5 × Fin 3
abbrev Filling := Cell ≃ Fin 15

/-- The two endpoints straddling successive rows have adjacent ranks. -/
def table (b : Bits) (p : Cell) : Fin 15 :=
  ![![0, 1, if b 0 then 2 else 3],
    ![if b 0 then 3 else 2, 4, if b 1 then 5 else 6],
    ![if b 1 then 6 else 5, 7, if b 2 then 8 else 9],
    ![if b 2 then 9 else 8, 10, if b 3 then 11 else 12],
    ![if b 3 then 12 else 11, 13, 14]] p.1 p.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem tables_bijective : ∀ b : Bits, Function.Bijective (table b) := by decide

noncomputable def encode (b : Bits) : Filling := Equiv.ofBijective (table b) (tables_bijective b)

/-- Read the order of the two endpoints on each row boundary. -/
def decode (M : Filling) : Bits :=
  ![decide (M (0,2) < M (1,0)),
    decide (M (1,2) < M (2,0)),
    decide (M (2,2) < M (3,0)),
    decide (M (3,2) < M (4,0))]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem tables_valid : ∀ b : Bits, Valid (encode b) := by
  unfold Valid
  change ∀ b : Bits, ∀ i i' : Fin 5, ∀ j j' : Fin 3,
    ((i = i' ∧ j'.val = j.val+1) → table b (i,j) < table b (i',j')) ∧
    ((i'.val = i.val+1 ∧ j = j') → table b (i,j) < table b (i',j')) ∧
    ((i'.val = i.val+1 ∧ j'.val = j.val+1) → table b (i,j) < table b (i',j')) ∧
    ((i'.val = i.val+1 ∧ j'.val = j.val+1) → table b (i,j') < table b (i',j))
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem decode_encode : ∀ b : Bits, decode (encode b)=b := by
  change ∀ b : Bits, (![decide (table b (0,2) < table b (1,0)),decide (table b (1,2) < table b (2,0)),decide (table b (2,2) < table b (3,0)),decide (table b (3,2) < table b (4,0))] : Bits)=b
  decide

private theorem tightRanks (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℕ)
    (h0 : x0<x1) (h1 : x1<x2) (h2 : x2<x3) (h3 : x3<x4) (h4 : x4<x5) (h5 : x5<x6) (h6 : x6<x7) (h7 : x7<x8) (h8 : x8<x9) (h9 : x9<x10) (h10 : x10<x11) (h11 : x11<x12) (h12 : x12<x13) (h13 : x13<x14) (ht : x14<15) :
    x0=0 ∧ x1=1 ∧ x2=2 ∧ x3=3 ∧ x4=4 ∧ x5=5 ∧ x6=6 ∧ x7=7 ∧ x8=8 ∧ x9=9 ∧ x10=10 ∧ x11=11 ∧ x12=12 ∧ x13=13 ∧ x14=14 := by omega

private theorem gapRanks {a b : ℕ} (h : a≠b) : min a b < max a b := by omega

private theorem encode_decode {M : Filling} (h : Valid M) : encode (decode M) = M := by
  let v00 : ℕ := (M (0,0)).val
  let v01 : ℕ := (M (0,1)).val
  let v02 : ℕ := (M (0,2)).val
  let v10 : ℕ := (M (1,0)).val
  let v11 : ℕ := (M (1,1)).val
  let v12 : ℕ := (M (1,2)).val
  let v20 : ℕ := (M (2,0)).val
  let v21 : ℕ := (M (2,1)).val
  let v22 : ℕ := (M (2,2)).val
  let v30 : ℕ := (M (3,0)).val
  let v31 : ℕ := (M (3,1)).val
  let v32 : ℕ := (M (3,2)).val
  let v40 : ℕ := (M (4,0)).val
  let v41 : ℕ := (M (4,1)).val
  let v42 : ℕ := (M (4,2)).val
  have e00_01 : v00 < v01 := (h 0 0 0 1).1 ⟨rfl,rfl⟩
  have e01_02 : v01 < v02 := (h 0 0 1 2).1 ⟨rfl,rfl⟩
  have e01_10 : v01 < v10 := (h 0 1 0 1).2.2.2 ⟨rfl,rfl⟩
  have e02_11 : v02 < v11 := (h 0 1 1 2).2.2.2 ⟨rfl,rfl⟩
  have e10_11 : v10 < v11 := (h 1 1 0 1).1 ⟨rfl,rfl⟩
  have e11_12 : v11 < v12 := (h 1 1 1 2).1 ⟨rfl,rfl⟩
  have e11_20 : v11 < v20 := (h 1 2 0 1).2.2.2 ⟨rfl,rfl⟩
  have e12_21 : v12 < v21 := (h 1 2 1 2).2.2.2 ⟨rfl,rfl⟩
  have e20_21 : v20 < v21 := (h 2 2 0 1).1 ⟨rfl,rfl⟩
  have e21_22 : v21 < v22 := (h 2 2 1 2).1 ⟨rfl,rfl⟩
  have e21_30 : v21 < v30 := (h 2 3 0 1).2.2.2 ⟨rfl,rfl⟩
  have e22_31 : v22 < v31 := (h 2 3 1 2).2.2.2 ⟨rfl,rfl⟩
  have e30_31 : v30 < v31 := (h 3 3 0 1).1 ⟨rfl,rfl⟩
  have e31_32 : v31 < v32 := (h 3 3 1 2).1 ⟨rfl,rfl⟩
  have e31_40 : v31 < v40 := (h 3 4 0 1).2.2.2 ⟨rfl,rfl⟩
  have e32_41 : v32 < v41 := (h 3 4 1 2).2.2.2 ⟨rfl,rfl⟩
  have e40_41 : v40 < v41 := (h 4 4 0 1).1 ⟨rfl,rfl⟩
  have e41_42 : v41 < v42 := (h 4 4 1 2).1 ⟨rfl,rfl⟩
  have ne02 : v02 ≠ v10 := fun e => (by decide : ((0,2) : Cell) ≠ (1,0)) (M.injective (Fin.ext e))
  have ne12 : v12 ≠ v20 := fun e => (by decide : ((1,2) : Cell) ≠ (2,0)) (M.injective (Fin.ext e))
  have ne22 : v22 ≠ v30 := fun e => (by decide : ((2,2) : Cell) ≠ (3,0)) (M.injective (Fin.ext e))
  have ne32 : v32 ≠ v40 := fun e => (by decide : ((3,2) : Cell) ≠ (4,0)) (M.injective (Fin.ext e))
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14⟩ := tightRanks
    v00 v01 (min v02 v10) (max v02 v10) v11 (min v12 v20) (max v12 v20) v21 (min v22 v30) (max v22 v30) v31 (min v32 v40) (max v32 v40) v41 v42
    e00_01
    (lt_min e01_02 e01_10)
    (gapRanks ne02)
    (max_lt e02_11 e10_11)
    (lt_min e11_12 e11_20)
    (gapRanks ne12)
    (max_lt e12_21 e20_21)
    (lt_min e21_22 e21_30)
    (gapRanks ne22)
    (max_lt e22_31 e30_31)
    (lt_min e31_32 e31_40)
    (gapRanks ne32)
    (max_lt e32_41 e40_41)
    e41_42 (M (4,2)).isLt
  apply Equiv.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · change table (decode M) (0,0) = M (0,0)
    exact Fin.ext q0.symm
  · change table (decode M) (0,1) = M (0,1)
    exact Fin.ext q1.symm
  · change table (decode M) (0,2) = M (0,2)
    by_cases e : M (0,2) < M (1,0)
    · have hv : v02 < v10 := e
      have hval : v02 = 2 := by have := q2; have := q3; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (2 : Fin 15) = M (0,2))
    · have hv : ¬ v02 < v10 := e
      have hval : v02 = 3 := by have := q2; have := q3; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (3 : Fin 15) = M (0,2))
  · change table (decode M) (1,0) = M (1,0)
    by_cases e : M (0,2) < M (1,0)
    · have hv : v02 < v10 := e
      have hval : v10 = 3 := by have := q2; have := q3; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (3 : Fin 15) = M (1,0))
    · have hv : ¬ v02 < v10 := e
      have hval : v10 = 2 := by have := q2; have := q3; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (2 : Fin 15) = M (1,0))
  · change table (decode M) (1,1) = M (1,1)
    exact Fin.ext q4.symm
  · change table (decode M) (1,2) = M (1,2)
    by_cases e : M (1,2) < M (2,0)
    · have hv : v12 < v20 := e
      have hval : v12 = 5 := by have := q5; have := q6; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (5 : Fin 15) = M (1,2))
    · have hv : ¬ v12 < v20 := e
      have hval : v12 = 6 := by have := q5; have := q6; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (6 : Fin 15) = M (1,2))
  · change table (decode M) (2,0) = M (2,0)
    by_cases e : M (1,2) < M (2,0)
    · have hv : v12 < v20 := e
      have hval : v20 = 6 := by have := q5; have := q6; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (6 : Fin 15) = M (2,0))
    · have hv : ¬ v12 < v20 := e
      have hval : v20 = 5 := by have := q5; have := q6; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (5 : Fin 15) = M (2,0))
  · change table (decode M) (2,1) = M (2,1)
    exact Fin.ext q7.symm
  · change table (decode M) (2,2) = M (2,2)
    by_cases e : M (2,2) < M (3,0)
    · have hv : v22 < v30 := e
      have hval : v22 = 8 := by have := q8; have := q9; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (8 : Fin 15) = M (2,2))
    · have hv : ¬ v22 < v30 := e
      have hval : v22 = 9 := by have := q8; have := q9; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (9 : Fin 15) = M (2,2))
  · change table (decode M) (3,0) = M (3,0)
    by_cases e : M (2,2) < M (3,0)
    · have hv : v22 < v30 := e
      have hval : v30 = 9 := by have := q8; have := q9; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (9 : Fin 15) = M (3,0))
    · have hv : ¬ v22 < v30 := e
      have hval : v30 = 8 := by have := q8; have := q9; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (8 : Fin 15) = M (3,0))
  · change table (decode M) (3,1) = M (3,1)
    exact Fin.ext q10.symm
  · change table (decode M) (3,2) = M (3,2)
    by_cases e : M (3,2) < M (4,0)
    · have hv : v32 < v40 := e
      have hval : v32 = 11 := by have := q11; have := q12; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (11 : Fin 15) = M (3,2))
    · have hv : ¬ v32 < v40 := e
      have hval : v32 = 12 := by have := q11; have := q12; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (12 : Fin 15) = M (3,2))
  · change table (decode M) (4,0) = M (4,0)
    by_cases e : M (3,2) < M (4,0)
    · have hv : v32 < v40 := e
      have hval : v40 = 12 := by have := q11; have := q12; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (12 : Fin 15) = M (4,0))
    · have hv : ¬ v32 < v40 := e
      have hval : v40 = 11 := by have := q11; have := q12; omega
      simpa [table,decode,e] using (Fin.ext hval.symm : (11 : Fin 15) = M (4,0))
  · change table (decode M) (4,1) = M (4,1)
    exact Fin.ext q13.symm
  · change table (decode M) (4,2) = M (4,2)
    exact Fin.ext q14.symm

theorem width_three : a 3 = 16 := by
  classical
  unfold a
  let target := (Finset.univ : Finset Filling).filter Valid
  have hc : (Finset.univ : Finset Bits).card = target.card := by
    apply Finset.card_bij' (fun b _ => encode b) (fun M _ => decode M)
    · exact fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,tables_valid b⟩
    · exact fun _ _ => Finset.mem_univ _
    · exact fun b _ => decode_encode b
    · exact fun M h => encode_decode (Finset.mem_filter.mp h).2
  change target.card = 16
  rw [← hc, Finset.card_univ, Fintype.card_fun]
  decide

#print axioms width_three
end FiveRowWidthThree
