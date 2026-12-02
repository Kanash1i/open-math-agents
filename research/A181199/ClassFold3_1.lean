import ClassRatOps
/-! Machine-checked aggregation for height 3 and width n+1.
The numerical data are exact fractions of integer polynomials in x=n−7. -/
namespace A181199.Folds.K3J1
open A181199.PathOracle A181199.RationalPathCheck A181199.Coefficients A181199.ClassTable
open A181199.ClassRatOps A181199.Paths A181199.PathExpression.DAG
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

private def f0 : Fraction := ⟨[1],[16,2]⟩
private def f1 : Fraction := ⟨[1],[240,62,4]⟩
private def f2 : Fraction := ⟨[],[1]⟩
private def q0 : QRow := ⟨f1,f2,f2⟩
private def f3 : Fraction := ⟨[12],[8,1]⟩
private def f4 : Fraction := ⟨[6],[960,368,47,2]⟩
private def q1 : QRow := ⟨f4,f2,f2⟩
private def f5 : Fraction := ⟨[-16],[1]⟩
private def f6 : Fraction := ⟨[-184551244002478080,-382144499248434048,-361386755209449504,-206391067020985536,-79282570584703240,-21581105095393600,-4268508963273424,-618121335172224,-65042349962952,-4850254628352,-243307689152,-7372144640,-102036608],[22862327728265625600,56011298737502085120,63819354724566653952,44862457006302620544,21759975046889980272,7714308548305377036,2065096647706677264,425084714091153315,67839065665185096,8394050238160878,798746867864856,57403931883723,3016221030432,109393232616,2448880128,25509168]⟩
private def f7 : Fraction := ⟨[-16],[15543540607795200,35256519385758720,36761275164871296,23330865472267392,10055975432910264,3108496253153148,709020943711938,120826347285501,15384187017342,1445504226309,97426952766,4460738607,124357194,1594323]⟩
private def q2 : QRow := ⟨f6,f7,f2⟩
private def f8 : Fraction := ⟨[-4],[8,1]⟩
private def f9 : Fraction := ⟨[-2],[512,192,24,1]⟩
private def q3 : QRow := ⟨f9,f2,f2⟩
private def f10 : Fraction := ⟨[4],[1]⟩
private def f11 : Fraction := ⟨[43168156687918080,89768272998057408,85272299176263696,48928516068145248,18887841108495236,5167884741725600,1027670586305960,149656965515520,15840703518180,1188529296192,60004337824,1830284032,25509184],[22862327728265625600,56011298737502085120,63819354724566653952,44862457006302620544,21759975046889980272,7714308548305377036,2065096647706677264,425084714091153315,67839065665185096,8394050238160878,798746867864856,57403931883723,3016221030432,109393232616,2448880128,25509168]⟩
private def f12 : Fraction := ⟨[-4],[15543540607795200,35256519385758720,36761275164871296,23330865472267392,10055975432910264,3108496253153148,709020943711938,120826347285501,15384187017342,1445504226309,97426952766,4460738607,124357194,1594323]⟩
private def q4 : QRow := ⟨f11,f12,f2⟩
private def f13 : Fraction := ⟨[1],[64,16,1]⟩
private def f14 : Fraction := ⟨[1],[512,192,24,1]⟩
private def q5 : QRow := ⟨f14,f2,f2⟩
private def f15 : Fraction := ⟨[87821140532186880,182420471903140368,173081793165576732,99191657479841064,38242082985830759,10449465249512600,2075069499868118,301750615169808,31891349022639,2389075772832,120419967880,3666944128,51018352],[22862327728265625600,56011298737502085120,63819354724566653952,44862457006302620544,21759975046889980272,7714308548305377036,2065096647706677264,425084714091153315,67839065665185096,8394050238160878,798746867864856,57403931883723,3016221030432,109393232616,2448880128,25509168]⟩
private def q6 : QRow := ⟨f15,f12,f2⟩
private def f16 : Fraction := ⟨[130989297220104960,272188744901197776,258354092341840428,148120173547986312,57129924094325995,15617349991238200,3102740086174078,451407580685328,47732052540819,3577605069024,180424305704,5497228160,76527536],[22862327728265625600,56011298737502085120,63819354724566653952,44862457006302620544,21759975046889980272,7714308548305377036,2065096647706677264,425084714091153315,67839065665185096,8394050238160878,798746867864856,57403931883723,3016221030432,109393232616,2448880128,25509168]⟩
private def f17 : Fraction := ⟨[-8],[15543540607795200,35256519385758720,36761275164871296,23330865472267392,10055975432910264,3108496253153148,709020943711938,120826347285501,15384187017342,1445504226309,97426952766,4460738607,124357194,1594323]⟩
private def q7 : QRow := ⟨f16,f17,f2⟩
private def f18 : Fraction := ⟨[41683329531567360,86884347091031856,82735104363214356,47593890724594680,18421440339654949,5054188975664200,1007942259049762,147220281376752,15630761531901,1176512115744,59593045592,1823907968,25509200],[22862327728265625600,56011298737502085120,63819354724566653952,44862457006302620544,21759975046889980272,7714308548305377036,2065096647706677264,425084714091153315,67839065665185096,8394050238160878,798746867864856,57403931883723,3016221030432,109393232616,2448880128,25509168]⟩
private def q8 : QRow := ⟨f18,f17,f2⟩
private def f19 : Fraction := ⟨[-47622638156970240,-98420050719134064,-92883883615411716,-52932392098796952,-20287043415016097,-5508972039909800,-1086855568074554,-156967017931824,-16470529477017,-1224580837536,-61238214520,-1849412224,-25509136],[7620775909421875200,18670432912500695040,21273118241522217984,14954152335434206848,7253325015629993424,2571436182768459012,688365549235559088,141694904697051105,22613021888395032,2798016746053626,266248955954952,19134643961241,1005407010144,36464410872,816293376,8503056]⟩
private def f20 : Fraction := ⟨[-8],[5181180202598400,11752173128586240,12253758388290432,7776955157422464,3351991810970088,1036165417717716,236340314570646,40275449095167,5128062339114,481834742103,32475650922,1486912869,41452398,531441]⟩
private def q9 : QRow := ⟨f19,f20,f2⟩
private def f21 : Fraction := ⟨[7211276916480,12046034338704,8923593403548,3850311078288,1067787717871,197925009874,24678774058,2030594556,105878127,3424122,86204,2456,32],[7620775909421875200,18670432912500695040,21273118241522217984,14954152335434206848,7253325015629993424,2571436182768459012,688365549235559088,141694904697051105,22613021888395032,2798016746053626,266248955954952,19134643961241,1005407010144,36464410872,816293376,8503056]⟩
private def q10 : QRow := ⟨f21,f20,f2⟩
private def f22 : Fraction := ⟨[4048,1586,207,9],[2]⟩
private def target : QRow := ⟨⟨height3shift1.constant,den0⟩,⟨height3shift1.three,den1⟩,⟨height3shift1.five,den2⟩⟩

theorem folded (n : ℕ) (x b t : ℝ) (hx : 0≤x) (hnx : (n:ℝ)=x+7) (hmatch : Matches n x b t) :
    (widthRatio 3 n 1 / (6:ℝ)) * scaledTable n 1 threeCoeffTable =
      normalized x b t height3shift1 := by
  have p34 : scaledShift n [0,0] = evaluate x b t row_34 := by
    have hi : 34 < (vertices n).length := by change 34<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s0 : scaledPart n 1 (.cycleTwo 1 1) = evaluate x b t q0 := by
    have divisor : (cycleDivisor n 1 [1,1])⁻¹ = value x f0 := by
      unfold value
      rw [show val x f0.num = 1 by norm_num [f0,val], one_div]
      congr 1
      norm_num [cycleDivisor,shiftOffsets,f0,val,hnx] <;> ring
    change scaledShift n [0,0] / _ = _
    rw [p34, div_eq_inv_mul,divisor]
    exact (scale_sound (f:=f0) (a:=row_34) (c:=q0) (by decide +kernel) hx b t)
  have p32 : scaledShift n [1] = evaluate x b t row_32 := by
    have hi : 32 < (vertices n).length := by change 32<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s1 : scaledPart n 1 (.path [2]) = evaluate x b t row_32 := p32
  have term0 : (12:ℝ)*scaledClass n 1 [(.cycleTwo 1 1),(.path [2])] = evaluate x b t q1 := by
    have scalar : interp x (.mul (.lit (fixed (12))) (.lit row_32.unit)) = value x f3 :=
      checked (by decide +kernel : verifies (.mul (.lit (fixed (12))) (.lit row_32.unit)) f3=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f3) (a:=q0) (c:=q1) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s0,s1]
    all_goals rw [pure (r:=row_32) (by constructor <;> rfl) x b t]
    all_goals ring
  have p40 : scaledShift n [0,0,1] = evaluate x b t row_40 := by
    have hi : 40 < (vertices n).length := by change 40<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s2 : scaledPart n 1 (.path [1,1,2]) = evaluate x b t row_40 := p40
  have term1 : (-16:ℝ)*scaledClass n 1 [(.path [1,1,2])] = evaluate x b t q2 := by
    have scalar : interp x (.lit (fixed (-16))) = value x f5 :=
      checked (by decide +kernel : verifies (.lit (fixed (-16))) f5=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f5) (a:=row_40) (c:=q2) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s2]
    all_goals ring
  have p35 : scaledShift n [0,1] = evaluate x b t row_35 := by
    have hi : 35 < (vertices n).length := by change 35<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s3 : scaledPart n 1 (.path [1,2]) = evaluate x b t row_35 := p35
  have term2 : (-4:ℝ)*scaledClass n 1 [(.path [1,2]),(.path [2])] = evaluate x b t q3 := by
    have scalar : interp x (.mul (.lit (fixed (-4))) (.lit row_32.unit)) = value x f8 :=
      checked (by decide +kernel : verifies (.mul (.lit (fixed (-4))) (.lit row_32.unit)) f8=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f8) (a:=row_35) (c:=q3) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s3,s1]
    all_goals rw [pure (r:=row_32) (by constructor <;> rfl) x b t]
    all_goals ring
  have p41 : scaledShift n [0,1,0] = evaluate x b t row_41 := by
    have hi : 41 < (vertices n).length := by change 41<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s4 : scaledPart n 1 (.path [1,2,1]) = evaluate x b t row_41 := p41
  have term3 : (4:ℝ)*scaledClass n 1 [(.path [1,2,1])] = evaluate x b t q4 := by
    have scalar : interp x (.lit (fixed (4))) = value x f10 :=
      checked (by decide +kernel : verifies (.lit (fixed (4))) f10=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f10) (a:=row_41) (c:=q4) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s4]
    all_goals ring
  have term4 : (1:ℝ)*scaledClass n 1 [(.path [2]),(.path [2]),(.path [2])] = evaluate x b t q5 := by
    have scalar : interp x (.mul (.mul (.lit (fixed (1))) (.lit row_32.unit)) (.lit row_32.unit)) = value x f13 :=
      checked (by decide +kernel : verifies (.mul (.mul (.lit (fixed (1))) (.lit row_32.unit)) (.lit row_32.unit)) f13=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f13) (a:=row_32) (c:=q5) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s1]
    all_goals rw [pure (r:=row_32) (by constructor <;> rfl) x b t]
    all_goals ring
  have p45 : scaledShift n [1,-1,1] = evaluate x b t row_45 := by
    have hi : 45 < (vertices n).length := by change 45<314; decide
    exact hmatch _ (List.getElem_mem hi)
  have s5 : scaledPart n 1 (.path [2,0,2]) = evaluate x b t row_45 := p45
  have term5 : (4:ℝ)*scaledClass n 1 [(.path [2,0,2])] = evaluate x b t q4 := by
    have scalar : interp x (.lit (fixed (4))) = value x f10 :=
      checked (by decide +kernel : verifies (.lit (fixed (4))) f10=true) hx
    simp only [interp,fixed_value] at scalar
    rw [← (scale_sound (f:=f10) (a:=row_45) (c:=q4) (by decide +kernel) hx b t), ← scalar]
    simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,s5]
    all_goals ring
  have total_sum : scaledTable n 1 threeCoeffTable = evaluate x b t q10 := by
    unfold scaledTable threeCoeffTable
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
    rw [term0, term1, term2, term3, term4, term5]
    rw [(add_sound (a:=q5) (d:=q4) (c:=q6) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q4) (d:=q6) (c:=q7) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q3) (d:=q7) (c:=q8) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q2) (d:=q8) (c:=q9) (by decide +kernel) hx b t)]
    rw [(add_sound (a:=q1) (d:=q9) (c:=q10) (by decide +kernel) hx b t)]
  have W : widthRatio 3 n 1 / (6:ℝ) = value x f22 := by
    norm_num [widthRatio,Finset.prod_range_succ,value,f22,val,hnx] <;> ring
  rw [W,total_sum]
  apply Eq.trans (scale_sound (f:=f22) (a:=q10) (c:=target) (by decide +kernel) hx b t)
  change evaluate x b t target = normalized x b t height3shift1
  simp only [target,evaluate,value,normalized,linearValue]
  ring

#print axioms folded
end A181199.Folds.K3J1
