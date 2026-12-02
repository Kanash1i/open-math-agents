import PeriodicExceptions

/-! Fewer samples than distinct positive frequencies leave a nontrivial sum which
can vanish on the prescribed samples. At the dimension bound these are all its zeros. -/
namespace A399743.Periodic
open Finset

theorem annihilating_coefficients {d : ℕ} (b : Fin d → ℝ) (T : Finset ℕ) (ht : T.card < d) :
    ∃ a : Fin d → ℝ, (∃ i, a i ≠ 0) ∧ ∀ n∈T, ∑ i, a i*b i^n = 0 := by
  classical
  let M : Matrix T (Fin d) ℝ := fun n i => b i ^ (n:ℕ)
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using ht)
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨a,?_,?_⟩
  · by_contra! hall
    exact hne (funext hall)
  · intro n hn
    have zero := congrFun (LinearMap.mem_ker.mp ha) (⟨n,hn⟩ : T)
    change (∑ i, b i ^ n * a i) = (0 : ℝ) at zero
    simpa only [mul_comm] using zero

/-- A power sum with the maximal possible number of distinct zeros has no
other natural-number zeros. -/
theorem exact_zero_set {d : ℕ} (b a : Fin d → ℝ) (hb : Function.Injective b)
    (positive : ∀ i, 0 < b i) (nonzero : ∃ i, a i ≠ 0) (T : Finset ℕ)
    (ht : T.card+1=d) (zeros : ∀ n∈T, ∑ i, a i*b i^n = 0) :
    ∀ n, (∑ i, a i*b i^n) = 0 ↔ n∈T := by
  classical
  let S := univ.image b
  let c := fun x : ℝ => ∑ i : Fin d, if b i=x then a i else 0
  have pull (i : Fin d) : c (b i)=a i := by simp [c,hb.eq_iff]
  have eqn (n : ℕ) : (∑ x∈S, c x*x^n) = ∑ i, a i*b i^n := by
    rw [Finset.sum_image (f:=fun x => c x*x^n) hb.injOn]
    simp only [pull]
  have pos : ∀ x∈S,0<x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact positive i
  obtain ⟨i,hi⟩ := nonzero
  have nz : ∃ x∈S, c x ≠ 0 := ⟨b i,mem_image_of_mem _ (mem_univ i),by rwa [pull]⟩
  intro n
  refine ⟨fun h => ?_,zeros n⟩
  by_contra hn
  have lim := Fib743.ExpZeros.card_power_zeros_lt S (insert n T) c pos nz (by
    intro k hk
    rw [eqn]
    rcases Finset.mem_insert.mp hk with rfl|hm
    · exact h
    · exact zeros _ hm)
  rw [Finset.card_insert_of_notMem hn,show S.card=d by simp [S,Finset.card_image_of_injective _ hb]] at lim
  omega

end A399743.Periodic
