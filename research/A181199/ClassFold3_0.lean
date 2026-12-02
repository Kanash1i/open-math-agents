import ClassRatOps
/-! Machine-checked aggregation for height 3 and width n+0.
The numerical data are exact fractions of integer polynomials in x=n−7. -/
namespace A181199.Folds.K3J0
open A181199.PathOracle A181199.RationalPathCheck A181199.Coefficients A181199.ClassTable
open A181199.ClassRatOps A181199.Paths A181199.PathExpression.DAG
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

private def f0 : Fraction := ⟨[1],[14,2]⟩
private def f1 : Fraction := ⟨[7,1],[26,4]⟩
private def f2 : Fraction := ⟨[],[1]⟩
private def q0 : QRow := ⟨f1,f2,f2⟩
private def f3 : Fraction := ⟨[12],[1]⟩
private def f4 : Fraction := ⟨[42,6],[13,2]⟩
private def q1 : QRow := ⟨f4,f2,f2⟩
private def f5 : Fraction := ⟨[-16],[1]⟩
private def f6 : Fraction := ⟨[-8145187255296,-13595616504000,-10054302604080,-4323742054168,-1191576328152,-218240730840,-26564790360,-2072266512,-94007712,-1889600],[1961044525440,3284370761256,2437546020426,1052185012749,291120324561,53541983097,6545837529,512978346,23383404,472392]⟩
private def f7 : Fraction := ⟨[16],[1279935820800,2401727993280,2020669732224,1003828024980,326093472540,72382100175,11118207177,1167005070,80109810,3247695,59049]⟩
private def q2 : QRow := ⟨f6,f7,f2⟩
private def f8 : Fraction := ⟨[-4],[1]⟩
private def f9 : Fraction := ⟨[-2],[1]⟩
private def q3 : QRow := ⟨f9,f2,f2⟩
private def f10 : Fraction := ⟨[4],[1]⟩
private def f11 : Fraction := ⟨[1885792237056,3169837396512,2361516389832,1023434511956,284346567084,52523783484,6450477468,507890064,23264880,472384],[1961044525440,3284370761256,2437546020426,1052185012749,291120324561,53541983097,6545837529,512978346,23383404,472392]⟩
private def f12 : Fraction := ⟨[4],[1279935820800,2401727993280,2020669732224,1003828024980,326093472540,72382100175,11118207177,1167005070,80109810,3247695,59049]⟩
private def q4 : QRow := ⟨f11,f12,f2⟩
private def f13 : Fraction := ⟨[1],[1]⟩
private def q5 : QRow := ⟨f13,f2,f2⟩
private def f14 : Fraction := ⟨[3846836762496,6454208157768,4799062410258,2075619524705,575466891645,106065766581,12996314997,1020868410,46648284,944776],[1961044525440,3284370761256,2437546020426,1052185012749,291120324561,53541983097,6545837529,512978346,23383404,472392]⟩
private def q6 : QRow := ⟨f14,f12,f2⟩
private def f15 : Fraction := ⟨[5732628999552,9624045554280,7160578800090,3099054036661,859813458729,158589550065,19446792465,1528758474,69913164,1417160],[1961044525440,3284370761256,2437546020426,1052185012749,291120324561,53541983097,6545837529,512978346,23383404,472392]⟩
private def f16 : Fraction := ⟨[8],[1279935820800,2401727993280,2020669732224,1003828024980,326093472540,72382100175,11118207177,1167005070,80109810,3247695,59049]⟩
private def q7 : QRow := ⟨f15,f16,f2⟩
private def f17 : Fraction := ⟨[1810539948672,3055304031768,2285486759238,994684011163,277572809607,51505583871,6355117407,502801782,23146356,472376],[1961044525440,3284370761256,2437546020426,1052185012749,291120324561,53541983097,6545837529,512978346,23383404,472392]⟩
private def q8 : QRow := ⟨f17,f16,f2⟩
private def f18 : Fraction := ⟨[-2111549102208,-3513437490744,-2589605281614,-1109686014335,-304667839515,-55578382323,-6736557651,-523154910,-23620452,-472408],[653681508480,1094790253752,812515340142,350728337583,97040108187,17847327699,2181945843,170992782,7794468,157464]⟩
private def f19 : Fraction := ⟨[8],[426645273600,800575997760,673556577408,334609341660,108697824180,24127366725,3706069059,389001690,26703270,1082565,19683]⟩
private def q9 : QRow := ⟨f18,f19,f2⟩
private def f20 : Fraction := ⟨[345002112,369547704,146390046,20053051,-3036855,-1551003,-247731,-20136,-852,-16],[653681508480,1094790253752,812515340142,350728337583,97040108187,17847327699,2181945843,170992782,7794468,157464]⟩
private def q10 : QRow := ⟨f20,f19,f2⟩
private def f21 : Fraction := ⟨[1],[6]⟩
private def target : QRow := ⟨⟨height3shift0.constant,den0⟩,⟨height3shift0.three,den1⟩,⟨height3shift0.five,den2⟩⟩

theorem folded (n : ℕ) (x b t : ℝ) (hx : 0≤x) (hnx : (n:ℝ)=x+7) (hmatch : Matches n x b t) :
    (widthRatio 3 n 0 / (6:ℝ)) * scaledTable n 0 threeCoeffTable =
      normalized x b t height3shift0 := by
  have p2 : scaledShift n [-1,-1] = evaluate x b t row_2 := by
    have hi : 2 < (vertices n).length := by change 2<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s0 : scaledPart n 0 (.cycleTwo 1 1) = evaluate x b t q0 := by
    have divisor : (cycleDivisor n 0 [1,1])⁻¹ = value x f0 := by
      unfold value
      rw [show val x f0.num = 1 by norm_num [f0,val], one_div]
      congr 1
      norm_num [cycleDivisor,shiftOffsets,f0,val,hnx] <;> ring
    change scaledShift n [-1,-1] / _ = _
    rw [p2, div_eq_inv_mul,divisor]
    exact (scale_sound (f:=f0) (a:=row_2) (c:=q0) (by decide +kernel) hx b t)
  have p0 : scaledShift n [0] = evaluate x b t row_0 := by
    have hi : 0 < (vertices n).length := by change 0<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s1 : scaledPart n 0 (.path [2]) = evaluate x b t row_0 := p0
  have term0 : (12:ℝ)*scaledClass n 0 [(.cycleTwo 1 1),(.path [2])] = evaluate x b t q1 := by
    have scalar : interp x (.mul (.lit (fixed (12))) (.lit row_0.unit)) = value x f3 :=
      checked (by decide +kernel : verifies (.mul (.lit (fixed (12))) (.lit row_0.unit)) f3=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f3) (a:=q0) (c:=q1) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s0,s1]
    all_goals rw [pure (r:=row_0) (by constructor <;> rfl) x b t]
    all_goals ring
  have p28 : scaledShift n [-1,-1,0] = evaluate x b t row_28 := by
    have hi : 28 < (vertices n).length := by change 28<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s2 : scaledPart n 0 (.path [1,1,2]) = evaluate x b t row_28 := p28
  have term1 : (-16:ℝ)*scaledClass n 0 [(.path [1,1,2])] = evaluate x b t q2 := by
    have scalar : interp x (.lit (fixed (-16))) = value x f5 :=
      checked (by decide +kernel : verifies (.lit (fixed (-16))) f5=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f5) (a:=row_28) (c:=q2) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s2]
    all_goals ring
  have p3 : scaledShift n [-1,0] = evaluate x b t row_3 := by
    have hi : 3 < (vertices n).length := by change 3<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s3 : scaledPart n 0 (.path [1,2]) = evaluate x b t row_3 := p3
  have term2 : (-4:ℝ)*scaledClass n 0 [(.path [1,2]),(.path [2])] = evaluate x b t q3 := by
    have scalar : interp x (.mul (.lit (fixed (-4))) (.lit row_0.unit)) = value x f8 :=
      checked (by decide +kernel : verifies (.mul (.lit (fixed (-4))) (.lit row_0.unit)) f8=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f8) (a:=row_3) (c:=q3) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s3,s1]
    all_goals rw [pure (r:=row_0) (by constructor <;> rfl) x b t]
    all_goals ring
  have p29 : scaledShift n [-1,0,-1] = evaluate x b t row_29 := by
    have hi : 29 < (vertices n).length := by change 29<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s4 : scaledPart n 0 (.path [1,2,1]) = evaluate x b t row_29 := p29
  have term3 : (4:ℝ)*scaledClass n 0 [(.path [1,2,1])] = evaluate x b t q4 := by
    have scalar : interp x (.lit (fixed (4))) = value x f10 :=
      checked (by decide +kernel : verifies (.lit (fixed (4))) f10=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f10) (a:=row_29) (c:=q4) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s4]
    all_goals ring
  have term4 : (1:ℝ)*scaledClass n 0 [(.path [2]),(.path [2]),(.path [2])] = evaluate x b t q5 := by
    have scalar : interp x (.mul (.mul (.lit (fixed (1))) (.lit row_0.unit)) (.lit row_0.unit)) = value x f13 :=
      checked (by decide +kernel : verifies (.mul (.mul (.lit (fixed (1))) (.lit row_0.unit)) (.lit row_0.unit)) f13=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f13) (a:=row_0) (c:=q5) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s1]
    all_goals rw [pure (r:=row_0) (by constructor <;> rfl) x b t]
    all_goals ring
  have p33 : scaledShift n [0,-2,0] = evaluate x b t row_33 := by
    have hi : 33 < (vertices n).length := by change 33<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s5 : scaledPart n 0 (.path [2,0,2]) = evaluate x b t row_33 := p33
  have term5 : (4:ℝ)*scaledClass n 0 [(.path [2,0,2])] = evaluate x b t q4 := by
    have scalar : interp x (.lit (fixed (4))) = value x f10 :=
      checked (by decide +kernel : verifies (.lit (fixed (4))) f10=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f10) (a:=row_33) (c:=q4) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s5]
    all_goals ring
  have total_sum : scaledTable n 0 threeCoeffTable = evaluate x b t q10 := by
    unfold scaledTable threeCoeffTable
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
    rw [term0, term1, term2, term3, term4, term5]
    rw [(add_sound (a:=q5) (d:=q4) (c:=q6) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q4) (d:=q6) (c:=q7) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q3) (d:=q7) (c:=q8) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q2) (d:=q8) (c:=q9) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q1) (d:=q9) (c:=q10) (by decide +kernel) hx b t)]
  have W : widthRatio 3 n 0 / (6:ℝ) = value x f21 := by
    norm_num [widthRatio,Finset.prod_range_succ,value,f21,val,hnx] <;> ring
  rw [W,total_sum]
  apply Eq.trans (scale_sound (f:=f21) (a:=q10) (c:=target) (by decide +kernel) hx b t)
  change evaluate x b t target = normalized x b t height3shift0
  simp only [target,evaluate,value,normalized,linearValue]
  ring

#print axioms folded
end A181199.Folds.K3J0
