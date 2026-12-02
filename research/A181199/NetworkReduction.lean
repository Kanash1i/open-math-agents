import Contractions

namespace A181199.Networks

def touches {d : ℕ} (v : Fin d) (e : Arrow d) : Bool := decide (e.src = .var v ∨ e.dst = .var v)

private theorem partition_perm {α : Type*} (f : α → Bool) (l : List α) :
    l.Perm (l.filter f ++ l.filter (fun a => !(f a))) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : f a with
    | true => simpa [List.filter_cons,h] using ih.cons a
    | false =>
      simp only [List.filter_cons,h,Bool.not_false,if_true,Bool.false_eq_true,if_false]
      exact (ih.cons a).trans List.perm_middle.symm

def combine {d : ℕ} (v : Fin d) (a b : Arrow d) : Option (Arrow d) :=
  if a.dst = .var v ∧ b.src = .var v ∧ a.src ≠ .var v ∧ b.dst ≠ .var v ∧
      (a.power=⟨0,0⟩ ∨ b.power=⟨0,0⟩) then
    some ⟨a.src,b.dst,⟨a.power.slope+b.power.slope,a.power.offset+b.power.offset+1⟩⟩
  else none

private theorem combine_sound {d : ℕ} (v : Fin (d+1)) {a b e : Arrow (d+1)}
    (g : List (Arrow (d+1))) (avoid : Avoids g v) (hc : combine v a b = some e) (n : ℕ) :
    value n (a::b::g) = value n (e::g) := by
  unfold combine at hc
  split at hc <;> rename_i h
  · obtain ⟨ad,bs,as',bd',zero⟩ := h
    injection hc with he
    subst e
    obtain ⟨s,t,p⟩ := a
    obtain ⟨u,w,q⟩ := b
    dsimp only at ad bs
    subst t; subst u
    apply contract_chain v _ _ _ _ g as' bd' avoid n
    change p = ⟨0,0⟩ ∨ q = ⟨0,0⟩ at zero
    rcases zero with h|h
    · exact Or.inl (by simp [h,Power.val])
    · exact Or.inr (by simp [h,Power.val])
  · contradiction

def localStep {d : ℕ} (v : Fin d) (t g : List (Arrow d)) : List (Arrow d) :=
  match t with
  | [e] =>
    if e.src = .var v ∧ e.dst ≠ .var v then ⟨.low,e.dst,incPower e.power⟩::g
    else if e.dst = .var v ∧ e.src ≠ .var v then ⟨e.src,.high,incPower e.power⟩::g
    else e::g
  | [a,b] =>
    match combine v a b with
    | some e => e::g
    | none => match combine v b a with
      | some e => e::g
      | none => a::b::g
  | l => l++g

private theorem localStep_sound {d : ℕ} (v : Fin (d+1)) (t g : List (Arrow (d+1)))
    (avoid : Avoids g v) (n : ℕ) : value n (t++g) = value n (localStep v t g) := by
  match t with
  | [] => rfl
  | [e] =>
    obtain ⟨s,t,p⟩ := e
    unfold localStep
    dsimp only
    split
    · rename_i h
      obtain ⟨rfl,ht⟩ := h
      exact contract_source v _ _ g ht avoid n
    · split
      · rename_i h
        obtain ⟨rfl,hs⟩ := h
        exact contract_sink v _ _ g hs avoid n
      · rfl
  | [a,b] =>
    simp only [localStep, List.cons_append, List.nil_append]
    cases hab : combine v a b with
    | some e => exact combine_sound v g avoid hab n
    | none =>
      cases hba : combine v b a with
      | none => rfl
      | some e => exact (value_perm n (List.Perm.swap b a g)).trans (combine_sound v g avoid hba n)
  | a::b::c::l => rfl

/-- Check and apply one integral-preserving vertex elimination. -/
def reduceVertex {d : ℕ} (v : Fin d) (g : List (Arrow d)) : List (Arrow d) :=
  localStep v (g.filter (touches v)) (g.filter (fun a => !(touches v a)))

theorem reduceVertex_sound {d : ℕ} (v : Fin (d+1)) (g : List (Arrow (d+1))) (n : ℕ) :
    value n g = value n (reduceVertex v g) := by
  refine (value_perm n (partition_perm (touches v) g)).trans (localStep_sound v _ _ ?_ n)
  intro e he
  simpa [touches] using (List.mem_filter.mp he).2

def reduceAlong {d : ℕ} (vs : List (Fin d)) (g : List (Arrow d)) : List (Arrow d) :=
  vs.foldl (fun h v => reduceVertex v h) g

theorem reduceAlong_sound {d : ℕ} (vs : List (Fin (d+1))) (g : List (Arrow (d+1))) (n : ℕ) :
    value n g = value n (reduceAlong vs g) := by
  induction vs generalizing g with
  | nil => rfl
  | cons v vs ih => exact (reduceVertex_sound v g n).trans (ih _)

#print axioms reduceAlong_sound
end A181199.Networks
