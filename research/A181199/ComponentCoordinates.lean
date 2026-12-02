import ScaledClass
import CycleTraversal

/-! The analytic justification of the symbolic path and cycle values. -/
namespace A181199.ClassTable
open A181199.Networks A181199.Paths A181199.ShortCycles

/-- The number of Volterra kernels contributing one factorial each. -/
def componentSize : Shape → ℕ
  | .path os => os.length
  | .cycleTwo .. => 2
  | .cycleFour .. => 4

def classSize (cs : List Shape) : ℕ := (cs.map componentSize).sum

private theorem scaledOffsets (n j : ℕ) (hn : 2 ≤ n+j) (os : List ℕ) :
    scaledShift n (shiftOffsets j os) = (n.factorial:ℝ)^os.length *
      canonicalI os.length (fun i => (affine (os[i]?.getD 0)).val (n+j-2)) := by
  unfold scaledShift
  rw [show (shiftOffsets j os).length=os.length by simp [shiftOffsets]]
  unfold scaledI
  congr 1
  apply canonicalI_congr
  intro i hi
  simp only [shiftedExponent,shiftOffsets,List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some,affine,Power.val,one_mul]
  omega

private theorem divisor2 (n j a b : ℕ) (hn : 2 ≤ n+j) :
    cycleDivisor n j [a,b] = ((2+(affine a).val (n+j-2)+(affine b).val (n+j-2):ℕ):ℝ) := by
  have h : ((n+j-2:ℕ):ℝ) = (n:ℝ)+j-2 := by push_cast [Nat.cast_sub hn]; ring
  simp [cycleDivisor,shiftOffsets,affine,Power.val,Nat.cast_add,h]
  ring

private theorem divisor4 (n j a b c d : ℕ) (hn : 2 ≤ n+j) :
    cycleDivisor n j [a,b,c,d] =
      ((4+(affine a).val (n+j-2)+(affine b).val (n+j-2)+(affine c).val (n+j-2)+(affine d).val (n+j-2):ℕ):ℝ) := by
  have h : ((n+j-2:ℕ):ℝ) = (n:ℝ)+j-2 := by push_cast [Nat.cast_sub hn]; ring
  simp [cycleDivisor,shiftOffsets,affine,Power.val,Nat.cast_add,h]
  ring

private theorem openTwo (n j a b : ℕ) (hn : 2 ≤ n+j) :
    scaledShift n (shiftOffsets j [a,b]) = (n.factorial:ℝ)^2 *
      canonicalI 2 (twoPowers ((affine a).val (n+j-2)) ((affine b).val (n+j-2))) := by
  rw [scaledOffsets n j hn]
  congr 1

private theorem openFour (n j a b c d : ℕ) (hn : 2 ≤ n+j) :
    scaledShift n (shiftOffsets j [a,b,c,d]) = (n.factorial:ℝ)^4 *
      canonicalI 4 (fourPowers ((affine a).val (n+j-2)) ((affine b).val (n+j-2))
        ((affine c).val (n+j-2)) ((affine d).val (n+j-2))) := by
  rw [scaledOffsets n j hn]
  congr 1

theorem scaledPart_value (n j : ℕ) (hn : 2 ≤ n+j) (sh : Shape) (hs : 0 < componentSize sh) :
    scaledPart n j sh = (n.factorial:ℝ)^(componentSize sh) * shapeValue (n+j-2) sh := by
  cases sh with
  | path os =>
    simp only [componentSize] at hs ⊢
    rw [scaledPart, scaledOffsets n j hn]
    unfold shapeValue standard
    rw [value_pinnedPath]
    rw [show os.length-1+1=os.length by omega]
  | cycleTwo a b =>
    simp only [scaledPart,componentSize,shapeValue,standard,cycleTwo_value]
    rw [openTwo n j a b hn,divisor2 n j a b hn,mul_div_assoc]
  | cycleFour a b c d =>
    simp only [scaledPart,componentSize,shapeValue,standard,cycleFour_value]
    rw [openFour n j a b c d hn,openFour n j c d a b hn,divisor4 n j a b c d hn, ← mul_add, mul_div_assoc]

theorem scaledClass_value (n j : ℕ) (hn : 2 ≤ n+j) (cs : List Shape)
    (hs : ∀ sh ∈ cs, 0 < componentSize sh) :
    scaledClass n j cs = (n.factorial:ℝ)^(classSize cs) * classValue (n+j-2) cs := by
  induction cs with
  | nil => simp [scaledClass,classValue,classSize]
  | cons sh cs ih =>
    have front := scaledPart_value n j hn sh (hs sh (List.mem_cons_self ..))
    have rest := ih (fun s h => hs s (List.mem_cons_of_mem sh h))
    change scaledPart n j sh * scaledClass n j cs =
      (n.factorial:ℝ)^(componentSize sh+classSize cs) * (shapeValue (n+j-2) sh * classValue (n+j-2) cs)
    rw [front,rest,pow_add]
    ring

/-- Weighted sums in certificate order. -/
noncomputable def scaledTable (n j : ℕ) (t : List (ℤ × List Shape)) : ℝ :=
  (t.map (fun x => (x.1:ℝ) * scaledClass n j x.2)).sum

noncomputable def integralTable (d : ℕ) (t : List (ℤ × List Shape)) : ℝ :=
  (t.map (fun x => (x.1:ℝ) * classValue d x.2)).sum

def fixedSize (k : ℕ) (t : List (ℤ × List Shape)) : Prop :=
  ∀ x ∈ t, classSize x.2 = k ∧ ∀ sh ∈ x.2, 0 < componentSize sh

theorem scaledTable_value (n j k : ℕ) (hn : 2 ≤ n+j) (t : List (ℤ × List Shape))
    (hs : fixedSize k t) : scaledTable n j t = (n.factorial:ℝ)^k * integralTable (n+j-2) t := by
  induction t with
  | nil => simp [scaledTable,integralTable]
  | cons x xs ih =>
    have good := hs x (List.mem_cons_self ..)
    have part := scaledClass_value n j hn x.2 good.2
    rw [good.1] at part
    have rest := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
    change (x.1:ℝ)*scaledClass n j x.2 + scaledTable n j xs =
      (n.factorial:ℝ)^k*((x.1:ℝ)*classValue (n+j-2) x.2 + integralTable (n+j-2) xs)
    rw [part,rest]
    ring

theorem five_scaledTable (n j : ℕ) (hn : 2 ≤ n+j) :
    scaledTable n j coeffTable = (n.factorial:ℝ)^5 * integralTable (n+j-2) coeffTable := by
  apply scaledTable_value n j 5 hn
  unfold fixedSize
  decide

theorem three_scaledTable (n j : ℕ) (hn : 2 ≤ n+j) :
    scaledTable n j threeCoeffTable = (n.factorial:ℝ)^3 * integralTable (n+j-2) threeCoeffTable := by
  apply scaledTable_value n j 3 hn
  unfold fixedSize
  decide

#print axioms five_scaledTable
#print axioms three_scaledTable
end A181199.ClassTable
