import PanSun

namespace PanSun.Boundary
open Finset

/-- The square factor disappears and reciprocity cancels the sign of the negative difference. -/
theorem difference_symbol {p q U D : ℕ} (hpq : p < q) (hgap : q-p=U^2*D) (hq : Odd q)
    (hd : D%4=3) (hc : U.Coprime q) : jacobiSym (p:ℤ) q=jacobiSym (q:ℤ) D := by
  have e : (q:ℤ)=(p:ℤ)+(U:ℤ)^2*D := by exact_mod_cast (show q=p+U^2*D by omega)
  have em : (p:ℤ)%q = (-((U:ℤ)^2*D))%q := by
    rw [show -((U:ℤ)^2*D) = p-q by omega, Int.sub_emod_right]
  have cop : (U:ℤ).gcd q=1 := by simpa [Int.gcd] using hc
  rw [jacobiSym.mod_left' em,jacobiSym.neg _ hq,jacobiSym.mul_left,jacobiSym.sq_one' cop,one_mul]
  have oddD : Odd D := Nat.odd_iff.mpr (by omega)
  have qodd := Nat.odd_iff.mp hq
  by_cases q1 : q%4=1
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' oddD q1, ZMod.χ₄_nat_one_mod_four q1, one_mul]
  · have q3 : q%4=3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hd q3,ZMod.χ₄_nat_three_mod_four q3]
    ring

/-- Occupying at least M+1 fine blocks forces three large groups to have more than m
occupied fine blocks, even if the other groups each have the greatest possible capacity. -/
theorem three_rich_groups (m L : ℕ) (hL : L=16*(m+1)) (v : Fin 17 → ℕ)
    (cap : ∀ i, v i ≤ 8*L+1) (occ : 17*L+3 ≤ ∑ i, v i) :
    3 ≤ (univ.filter (fun i => m < v i)).card := by
  classical
  let R := univ.filter (fun i => m < v i)
  have point (i : Fin 17) : v i ≤ m + if i ∈ R then 8*L+1-m else 0 := by
    by_cases rich : m < v i
    · have hi : i ∈ R := by simp [R,rich]
      simp only [hi,if_true]
      have := cap i
      omega
    · have hi : i ∉ R := by simp [R,rich]
      simp only [hi,if_false,Nat.add_zero]
      omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 17))) => point i)
  change 3 ≤ R.card
  by_contra! few
  have mul := Nat.mul_le_mul_right (8*L+1-m) (show R.card ≤ 2 by omega)
  have eq : (∑ i : Fin 17, (m + if i ∈ R then 8*L+1-m else 0)) =
      17*m+R.card*(8*L+1-m) := by
    simp [Finset.sum_add_distrib]
  rw [eq] at hsum
  omega

#print axioms difference_symbol
#print axioms three_rich_groups
end PanSun.Boundary
