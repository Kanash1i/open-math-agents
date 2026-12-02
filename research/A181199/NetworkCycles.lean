import NetworkComponents

/-! Opening cycle components expressed in the same graph language as the matching expansion. -/
namespace A181199.Networks

open A181199.CycleFaces A181199.OrderVolume A181199.ShortCycles A181199.Volterra
open A181199.Paths MeasureTheory

/-- Label k sources before k sinks. Each source joins the corresponding and the following sink. -/
def cycleNetwork (k : ℕ) (p : Fin (k+k) → Power) : List (Arrow (k+k)) :=
  List.ofFn (fun i => ⟨.var (cycleTail k i),.var (cycleHead k i),p i⟩)

theorem value_cycleNetwork (l : ℕ) (p : Fin ((l+1)+(l+1)) → Power) (n : ℕ) :
    value n (cycleNetwork (l+1) p) =
      ∫ x in cube _, graphWeight (cycleTail (l+1)) (cycleHead (l+1)) (fun i => (p i).val n) x := by
  rw [value, cubeMeasure_eq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weight,cycleNetwork,List.map_ofFn,List.prod_ofFn,Function.comp_apply,Arrow.eval,Node.eval,graphWeight]

theorem value_four_cycle (p : Fin 4 → Power) (n : ℕ) :
    (((4 + ∑ e, (p e).val n : ℕ) : ℝ)) * value n (cycleNetwork 2 p) =
    canonicalI 4 (fourPowers ((p 0).val n) ((p 2).val n) ((p 1).val n) ((p 3).val n)) +
    canonicalI 4 (fourPowers ((p 2).val n) ((p 0).val n) ((p 3).val n) ((p 1).val n)) := by
  rw [value_cycleNetwork 1 p]
  have eq := four_edge_cycle (fun i => (p i).val n)
  simpa [canonicalI,cap,show ¬ Even 3 by decide] using eq

def twoPowers (a b : ℕ) (i : ℕ) : ℕ := if i=0 then a else b

private theorem canonicalI_two (a b : ℕ) :
    canonicalI 2 (twoPowers a b) =
      ∫ x in cube (Fin 1), kernel a 0 (x 0) * kernel b 0 (x 0) := by
  rw [canonicalI_succ, pathIntegral,cubeMeasure_eq]
  apply integral_congr_ae
  filter_upwards with x
  norm_num [pathWeight,Finset.prod_range_succ,edge,vertex,twoPowers,cap]

/-- The double-edge cycle contributes one cut, with both ends pinned at zero. -/
theorem value_two_cycle (p : Fin 2 → Power) (n : ℕ) :
    (((2 + ∑ e, (p e).val n : ℕ) : ℝ)) * value n (cycleNetwork 1 p) =
      canonicalI 2 (twoPowers ((p 0).val n) ((p 1).val n)) := by
  rw [value_cycleNetwork 0 p, alternating_cycle_faces 0 (fun i => (p i).val n),Fin.sum_univ_one,
    canonicalI_two]
  let F (x : Fin 1 → ℝ) := kernel ((p 0).val n) (x 0) 1 * kernel ((p 1).val n) (x 0) 1
  have h0 (x : Fin 1 → ℝ) : graphWeight (cycleTail 1) (cycleHead 1) (fun i => (p i).val n)
      ((Fin.natAdd 1 (0:Fin 1)).insertNth 1 x) = F x := by
    rw [graphWeight, Fin.prod_univ_two]
    rfl
  simp only [h0]
  rw [← reflect_cube F]
  have h (d : ℕ) (t : ℝ) : kernel d (1-t) 1 = kernel d 0 t := by
    simpa only [sub_zero] using reflect_kernel d t 0
  simp only [F, Pi.sub_apply, Pi.one_apply, h]

end A181199.Networks
