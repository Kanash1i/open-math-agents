import PathSymmetry

namespace A181199.Paths
open Finset MeasureTheory
open A181199.Volterra

theorem goesLeft_iff {n : ℕ} (i : Fin (n+1)) (k : Fin n) :
    goesLeft i k ↔ k.val < i.val := Fin.succAbove_lt_iff_castSucc_lt i k

def leftIndices {n : ℕ} (i : Fin (n+1)) : Subtype (goesLeft i) ≃ Fin i.val where
  toFun k := ⟨k.val.val, (goesLeft_iff i _).mp k.property⟩
  invFun k := ⟨⟨k.val,by have := i.isLt; omega⟩, (goesLeft_iff i _).mpr k.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rightIndices {n : ℕ} (i : Fin (n+1)) : {k : Fin n // ¬goesLeft i k} ≃ Fin (n-i.val) where
  toFun k := ⟨k.val.val-i.val,by
    have h := k.val.isLt
    have hl := mt (goesLeft_iff i _).mpr k.property
    omega⟩
  invFun k := ⟨⟨i.val+k.val,by have := i.isLt; have := k.isLt; omega⟩,
    fun h => by have := (goesLeft_iff i _).mp h; dsimp at this; omega⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    have := mt (goesLeft_iff i _).mpr k.property
    dsimp; omega
  right_inv k := by apply Fin.ext; dsimp; omega

private theorem insert_before {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (k : Fin n)
    (hk : k.val < i.val) :
    i.insertNth (α := fun _ => ℝ) 0 y k.castSucc = y k := by
  rw [←i.succAbove_of_castSucc_lt k hk,i.insertNth_apply_succAbove]

private theorem insert_after {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (k : Fin n)
    (hk : i.val ≤ k.val) :
    i.insertNth (α := fun _ => ℝ) 0 y k.succ = y k := by
  rw [←i.succAbove_of_le_castSucc k hk,i.insertNth_apply_succAbove]

private theorem left_vertex {n : ℕ} (i : Fin (n+1)) (b : ℝ) (x : Subtype (goesLeft i) → ℝ)
    (h : ℕ) (hh : h ≤ i.val+1) :
    attached i b (extend (goesLeft i) x) h =
      vertex (cap i.val) (fun k => x ((leftIndices i).symm k)) h := by
  by_cases he : h=i.val+1
  · subst h; simp [attached,pin,vertex]
  rw [attached,pin,Function.update_of_ne he]
  by_cases h0 : h=0
  · simp [vertex,h0]
  have hl : h-1 < i.val := by omega
  have hi : h-1 < n := by have := i.isLt; omega
  simp only [vertex,if_neg h0,dif_pos (show h-1 < n+1 by omega),dif_pos hl]
  let a : Fin n := ⟨h-1,hi⟩
  rw [show (⟨h-1,by omega⟩ : Fin (n+1)) = a.castSucc by rfl,
    insert_before i _ a hl]
  simp [extend, (goesLeft_iff i a).mpr hl, leftIndices,a]

private theorem right_end {n : ℕ} (i : Fin (n+1)) :
    flipAt i.val (cap (n+1)) = cap (n-i.val) := by
  have hi : i.val ≤ n := by have := i.isLt; omega
  by_cases e : Even n <;> by_cases h : Even i.val <;>
    simp [flipAt,cap,Nat.even_add,Nat.even_sub hi,e,h]

private theorem right_vertex {n : ℕ} (i : Fin (n+1)) (x : {k : Fin n // ¬goesLeft i k} → ℝ)
    (h : ℕ) (hh : h ≤ n-i.val+1) :
    flipAt i.val (attached i (cap (n+1)) (extend (fun k => ¬goesLeft i k) x) (i.val+1+h)) =
      vertex (cap (n-i.val)) (fun k => flipAt i.val (x ((rightIndices i).symm k))) h := by
  by_cases h0 : h=0
  · subst h
    by_cases e : Even i.val <;> simp [attached,pin,vertex,cap,flipAt,e]
  have hi := i.isLt
  have hp : i.val+1+h ≠ i.val+1 := by omega
  have hz : i.val+1+h ≠ 0 := by omega
  rw [attached,pin,Function.update_of_ne hp]
  by_cases he : h=n-i.val+1
  · have hn : ¬i.val+1+h-1 < n+1 := by omega
    have hn' : ¬h-1 < n-i.val := by omega
    simpa only [vertex,if_neg hz,if_neg h0,dif_neg hn,dif_neg hn'] using right_end i
  have hl : h-1 < n-i.val := by omega
  have hi' : i.val+1+h-1 < n+1 := by omega
  simp only [vertex,if_neg hz,if_neg h0,dif_pos hi',dif_pos hl]
  let a : Fin n := ⟨i.val+(h-1),by omega⟩
  have ha : i.val ≤ a.val := by dsimp [a]; omega
  rw [show (⟨i.val+1+h-1,hi'⟩ : Fin (n+1)) = a.succ by apply Fin.ext; dsimp [a]; omega,
    insert_after i _ a ha]
  simp [extend, mt (goesLeft_iff i a).mp (not_lt.mpr ha),rightIndices,a]

private theorem right_edge {n : ℕ} (i : Fin (n+1)) (x : {k : Fin n // ¬goesLeft i k} → ℝ)
    (d k : ℕ) (hk : k < n-i.val+1) :
    edge (i.val+1+k) d (attached i (cap (n+1)) (extend (fun a => ¬goesLeft i a) x)) =
    edge k d (vertex (cap (n-i.val)) (fun a => flipAt i.val (x ((rightIndices i).symm a)))) := by
  unfold edge
  rw [←right_vertex i x k (by omega),←right_vertex i x (k+1) (by omega)]
  by_cases e : Even i.val <;> by_cases q : Even k <;>
    simp [flipAt,Nat.even_add,e,q,kernel_reflect,Nat.add_assoc]

theorem leftPiece_canonical {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ) (b : ℝ)
    (x : Subtype (goesLeft i) → ℝ) :
    leftPiece i p b x =
      pathWeight (i.val+1) (leftP p i.val) (vertex (cap i.val) (fun k => x ((leftIndices i).symm k))) := by
  unfold leftPiece pathWeight
  rw [show (range (n+2)).filter (fun k => k ≤ i.val) = range (i.val+1) by
    ext a; simp only [mem_filter,mem_range]; have := i.isLt; omega]
  apply prod_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have neq : k ≠ i.val+1 := by omega
  simp only [edge,left_vertex i b x k (by omega),left_vertex i b x (k+1) (by omega),bump,
    leftP,neq,or_false]

theorem rightPiece_canonical {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ)
    (x : {k : Fin n // ¬goesLeft i k} → ℝ) :
    rightPiece i p (cap (n+1)) x =
      pathWeight (n-i.val+1) (rightP p i.val)
        (vertex (cap (n-i.val)) (fun k => flipAt i.val (x ((rightIndices i).symm k)))) := by
  unfold rightPiece pathWeight
  have hi := i.isLt
  apply prod_bij' (fun k _ => k-(i.val+1)) (fun h _ => i.val+1+h)
  · intro k hk; simp only [mem_filter,mem_range] at hk ⊢; omega
  · intro k hk; simp only [mem_filter,mem_range] at hk ⊢; omega
  · intro k hk; simp only [mem_filter,mem_range] at hk; omega
  · intro h hh; omega
  · intro k hk
    simp only [mem_filter,mem_range] at hk
    let a := k-(i.val+1)
    have e : k = i.val+1+a := by dsimp [a]; omega
    have ha : a < n-i.val+1 := by dsimp [a]; omega
    change edge k (bump i.val p k) _ = edge a (rightP p i.val a) _
    have expEq : bump i.val p k = rightP p i.val a := by
      rw [e]; unfold bump rightP
      split_ifs <;> first | rfl | omega
    rw [expEq,e,right_edge i x _ a ha]

theorem boundary_canonical {n : ℕ} (i : Fin (n+1)) (p : ℕ → ℕ) :
    boundaryIntegral (n+1) p (cap (n+1)) i.val =
      canonicalI (i.val+1) (leftP p i.val) * canonicalI (n-i.val+1) (rightP p i.val) := by
  rw [boundary_factor,canonicalI_succ,canonicalI_succ]
  congr 1
  · simp_rw [leftPiece_canonical]
    exact integral_reindexed (leftIndices i) (fun z => pathWeight (i.val+1) (leftP p i.val) (vertex (cap i.val) z))
  · simp_rw [rightPiece_canonical]
    exact (integral_reindexed (rightIndices i) (fun z => pathWeight _ _ (vertex _ (fun k => flipAt i.val (z k))))).trans
      (integral_flipped i.val (fun z => pathWeight _ _ (vertex _ z)))

#print axioms boundary_canonical
end A181199.Paths
