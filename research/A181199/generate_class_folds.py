"""Generate exact rational computations for each component and weighted sum."""
import argparse,runpy,sys,tempfile
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('certificate',type=Path)
parser.add_argument('output_dir',type=Path)
parser.add_argument('--only',nargs=2,type=int)
args=parser.parse_args(); here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    sys.argv=[str(here/'generate_path_oracle.py'),str(args.certificate),str(Path(tmp)/'PathOracle.lean')]
    lib=runpy.run_path(str(here/'generate_path_oracle.py'))
K=lib['K'];X=lib['X'];pod=lib['path'];cert=lib['cert'];nodes=lib['nodes'];lit=lib['lit'];bt=lib['fraction_term']
one=K.one;zero=K.zero
def mul(a,k):return tuple(x*k for x in a)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def shapeTerm(sh):
    kind,vec=sh
    return '(.path '+lit(vec)+')' if kind=='p' else '(.cycle'+('Two' if len(vec)==2 else 'Four')+' '+' '.join(map(str,vec))+')'

def build(k,j):
    pref=f'K{k}J{j}'; ns='A181199.Folds.'+pref
    data=[];body=[]; qrs={};frs={}
    def frac(x):
        if x not in frs:
            nam=f'f{len(frs)}';frs[x]=nam;data.append('private def '+nam+' : Fraction := '+bt(x))
        return frs[x]
    def qrow(row):
        row=tuple(row)
        if row not in qrs:
            nam='q'+str(len(qrs));qrs[row]=nam
            data.append(f'private def {nam} : QRow := ⟨'+','.join(frac(x) for x in row)+'⟩')
        return qrs[row]
    h=lambda txt:body.append('  '+txt)
    def br(e):return '('+e+')'
    def evalR(q):return f'evaluate x b t {q}'
    def hsadd(q0,q1,q):return f'(add_sound (a:={q0}) (d:={q1}) (c:={q}) (by decide +kernel) hx b t)'
    def hssc(f,q0,q):return f'(scale_sound (f:={f}) (a:={q0}) (c:={q}) (by decide +kernel) hx b t)'
    used=set();partdata={}
    def path(v):
        idx=nodes[v];name='p'+str(idx);qn='row_'+str(idx);val=pod(v)
        if idx not in used:
            used.add(idx)
            h(f'have {name} : scaledShift n {lit(v)} = {evalR(qn)} := by')
            h(f'  have hi : {idx} < (vertices n).length := by change {idx}<314; decide')
            h(f'  exact hmatch _ (List.getElem_mem hi)')
        return val,qn,name
    def part(sh):
        if sh in partdata:return partdata[sh]
        tag,os=sh
        expected='scaledPart n '+str(j)+' '+shapeTerm(sh)
        v=tuple(a+j-2 for a in os); child,cq,cp=path(v)
        pname='s'+str(len(partdata))
        if tag=='p':
            rv=child;qr=cq
            h(f'have {pname} : {expected} = {evalR(qr)} := {cp}')
        else:
            inv=one/(len(v)*(X+7)+sum(v)+len(v));fn=frac(inv)
            if len(v)==4:
                other,oq,op=path(v[2:]+v[:2]);added=add(child,other);aq=qrow(added)
            else:added=child;aq=cq
            rv=mul(added,inv);qr=qrow(rv)
            h(f'have {pname} : {expected} = {evalR(qr)} := by')
            h(f'  have divisor : (cycleDivisor n {j} {lit(os)})⁻¹ = value x {fn} := by')
            h(f'    unfold value')
            h(f'    rw [show val x {fn}.num = 1 by norm_num [{fn},val], one_div]')
            h(f'    congr 1')
            h(f'    norm_num [cycleDivisor,shiftOffsets,{fn},val,hnx] <;> ring')
            if len(v)==4:
                h(f'  change (scaledShift n {lit(v)} + scaledShift n {lit(v[2:]+v[:2])}) / _ = _')
                sub=f', {op}' if cp!=op else ''
                h(f'  rw [{cp}{sub},div_eq_inv_mul,divisor, {hsadd(cq,oq,aq)}]')
            else:
                h(f'  change scaledShift n {lit(v)} / _ = _')
                h(f'  rw [{cp}, div_eq_inv_mul,divisor]')
            h(f'  exact {hssc(fn,aq,qr)}')
        partdata[sh]=rv,qr,pname
        return rv,qr,pname
    terms=list(sorted(cert.terms(k).items()))
    completed=[]
    for idx,(shapes,coef) in enumerate(terms):
        vals=[part(sh) for sh in shapes]
        nonpure=[i for i,(a,_,_) in enumerate(vals) if a[1] or a[2]];assert len(nonpure)<=1
        base=nonpure[0] if nonpure else 0
        factor=K(coef);ast=f'(.lit (fixed ({coef})))'
        for i,(v,qn,nm) in enumerate(vals):
            if i!=base:
                factor*=v[0];ast=f'(.mul {ast} (.lit {qn}.unit))'
        fName=frac(factor);row=mul(vals[base][0],factor);q=qrow(row);term='term'+str(idx)
        sList='['+','.join(map(shapeTerm,shapes))+']'
        h(f'have {term} : ({coef}:ℝ)*scaledClass n {j} {sList} = {evalR(q)} := by')
        h(f'  have scalar : interp x {ast} = value x {fName} :=')
        h(f'    checked (by decide +kernel : verifies {ast} {fName}=true) hx')
        h('  simp only [interp,fixed_value] at scalar')
        h(f'  rw [← {hssc(fName,vals[base][1],q)}, ← scalar]')
        h('  simp only [scaledClass,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,'
          +','.join(dict.fromkeys(z[2] for z in vals))+']')
        others=list(dict.fromkeys(z[1] for i,z in enumerate(vals) if i!=base))
        if others:
            # If the chosen linear factor also appears among the scalar factors, rewrite it on both sides.
            h('  all_goals rw ['+', '.join(f'pure (r:={qn}) (by constructor <;> rfl) x b t' for qn in others)+']')
        h('  all_goals ring')
        completed.append((row,q,term))
    row,q,acc=completed[-1]
    addProofs=[]
    for v0,q0,_ in reversed(completed[:-1]):
        nr=add(v0,row);new=qrow(nr)
        addProofs.append(hsadd(q0,q,new));row,q=nr,new
    table='coeffTable' if k==5 else 'threeCoeffTable'
    h(f'have total_sum : scaledTable n {j} {table} = {evalR(q)} := by')
    h(f'  unfold scaledTable {table}')
    h('  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.cast_ofNat,Int.cast_neg,Int.cast_one]')
    h('  rw ['+', '.join(z[2] for z in completed)+']')
    for pr in addProofs:h('  rw ['+pr+']')
    factor=one
    import math
    for d in range(1,k*j+1):factor*=k*(X+7)+d
    factor/=math.factorial(k)
    f=frac(factor);height=f'height{k}shift{j}'
    target='target'
    data.append(f'private def {target} : QRow := ⟨⟨{height}.constant,den0⟩,⟨{height}.three,den1⟩,⟨{height}.five,den2⟩⟩')
    h(f'have W : widthRatio {k} n {j} / ({math.factorial(k)}:ℝ) = value x {f} := by')
    h(f'  norm_num [widthRatio,Finset.prod_range_succ,value,{f},val,hnx] <;> ring')
    h('rw [W,total_sum]')
    h(f'apply Eq.trans {hssc(f,q,target)}')
    h(f'change evaluate x b t target = normalized x b t {height}')
    h('simp only [target,evaluate,value,normalized,linearValue]')
    h('ring')
    header=f'''import ClassRatOps
/-! Machine-checked aggregation for height {k} and width n+{j}.
The numerical data are exact fractions of integer polynomials in x=n−7. -/
namespace {ns}
open A181199.PathOracle A181199.RationalPathCheck A181199.Coefficients A181199.ClassTable
open A181199.ClassRatOps A181199.Paths A181199.PathExpression.DAG
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
'''
    textual=header+'\n'+'\n'.join(data)+f'''

theorem folded (n : ℕ) (x b t : ℝ) (hx : 0≤x) (hnx : (n:ℝ)=x+7) (hmatch : Matches n x b t) :
    (widthRatio {k} n {j} / ({math.factorial(k)}:ℝ)) * scaledTable n {j} {table} =
      normalized x b t {height} := by
'''+ '\n'.join(body)+f'\n\n#print axioms folded\nend {ns}\n'
    dest=args.output_dir/(f'ClassFold{k}_{j}.lean');dest.write_text(textual);print(dest.name,len(data),len(body),dest.stat().st_size,flush=True)
for k,j in [tuple(args.only)] if args.only else [(3,0),(3,1),(5,0),(5,1),(5,2),(5,3)]:
    build(k,j)
