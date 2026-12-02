"""Emit small checked rational identities for the path recurrence at x+7."""
import ast
import re
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
data = (root / 'PathOracle.lean').read_text()
nodes = {tuple(ast.literal_eval(k)): int(i) for k,i in re.findall(r'^  \| (\[.*?\]) => row_(\d+)',data,re.M)}
seq = sorted(nodes,key=nodes.get)
fields = ['unit','three','five']
def lst(a): return '['+','.join(map(str,a))+']'
def trim(a):
    while a and a[-1]==0: a.pop()
    return a
def fraction(a,b): return '⟨'+lst(trim(a))+','+lst(trim(b))+'⟩'
def lit(q): return '(.lit '+q+')'
def mul(a,b): return '(.mul '+a+' '+b+')'
def add(a,b): return '(.add '+a+' '+b+')'
zero = lit('qZero')
def leaf(v,c=0): return lit(f'row_{nodes[v]}.{fields[c]}')
def val(v,c=0): return f'value x row_{nodes[v]}.{fields[c]}'
def arule(i,j): return (-1)**(i+j+1)
def exp_for(v):
    l=len(v); i=v.index(max(v)); p=list(v);p[i]-=1; p=tuple(p)
    coeffs=[fraction([(-1)**i], [sum(8+a for a in p),l])]
    children=[p] if l%2 else []
    pairs=[]
    for j in range(l-1):
        a=list(p[:j+1]);b=list(p[j+1:]);a[-1]+=1;b[0]+=1
        a,b=tuple(a),tuple(b);pairs.append((a,b));children.extend([a,b])
        section=p[:j+1] if j<i else p[j+1:]
        sg=arule(i,j)*(1 if j<i else -1)
        coeffs.append(fraction([sum(8+x for x in section)*sg,len(section)*sg], [sum(8+x for x in p),l]))
    return i,p,coeffs,pairs,list(dict.fromkeys(children))
def setup():
    return '''namespace A181199.CertifiedPathOracle
open A181199.PathExpression A181199.PathExpression.DAG A181199.PathOracle A181199.RationalPathCheck
open Finset
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
'''
helpers='''import PathOracle
import PathDAG
'''+setup()+'''
def qZero : Fraction := ⟨[],[1]⟩
@[simp] theorem valueZero (x : ℝ) : value x qZero = 0 := by simp [value,qZero,Coefficients.val]
noncomputable def render (x : ℝ) (q : QRow) : PathExpression.Row :=
  ⟨value x q.unit,value x q.three,value x q.five⟩
theorem rowEq {a b : PathExpression.Row} (hu : a.unit=b.unit) (ht : a.three=b.three) (hf : a.five=b.five) : a=b := by
  cases a; cases b; simp_all
end A181199.CertifiedPathOracle
'''
(root/'NodeCertification.lean').write_text(helpers)
def lemma(num,v):
    l=len(v)
    goal=f'node{num} (x+7) = '+(f'render x row_{num}' if l>2 else val(v))
    head=f'theorem flat{num} (x : ℝ) (hx : 0 ≤ x) : {goal} := by'
    if l==1 or l%2 and v==v[::-1] and max(v)==l-7 and l>=3:
        return [head, f'  norm_num [node{num},single,baseThree,baseFive,render,row_{num},value,Coefficients.val,Int.toNat,Finset.prod_range_succ] <;> field_simp (disch := positivity) <;> ring']
    if v>v[::-1]:
        return [head, f'  exact flat{nodes[v[::-1]]} x hx']
    i,p,cs,pairs,children=exp_for(v)
    k=l-1
    sig=f'private theorem weights{num} (x z : ℝ) (hx : 0≤x) (vs : Fin {k} → ℝ) :'
    coeff=lambda j:'value x ('+cs[j]+' : Fraction)'
    rhs=coeff(0)+' * z'+''.join(' + '+coeff(j+1)+f' * vs {j}' for j in range(k))
    ls=[sig,f'    rule (x+7) {lst(p)} {i} z vs = {rhs} := by',
        f'  change (-1:ℝ)^{i} * (z / total (x+7) {lst(p)} + ∑ j : Fin {k}, factor (x+7) {lst(p)} {i} j.val * vs j) = _',
        ('  rw [Fin.sum_univ_one]' if k==1 else '  rw [Fin.sum_univ_'+{2:'two',3:'three',4:'four'}[k]+']'),
        '  norm_num [weight,total,factor,Finset.sum_range_succ,value,Coefficients.val]',
        '  ring_nf <;> field_simp (disch := positivity) <;> ring', '',head,'  unfold node'+str(num),
        '  rw ['+', '.join(f'flat{nodes[d]} x hx' for d in children)+']']
    if l>2: ls.append('  apply rowEq')
    for col in range(3 if l>2 else 1):
        pref='  · ' if l>2 else '  '
        ex=mul(lit(cs[0]),leaf(p,col) if l%2 else zero)
        for j,(a,b) in enumerate(pairs):
            if len(a)<=2 and len(b)<=2:
                prod=mul(leaf(a),leaf(b)) if col==0 else zero
            elif len(a)<=2: prod=mul(leaf(a),leaf(b,col))
            else: prod=mul(leaf(b),leaf(a,col))
            ex=add(ex,mul(lit(cs[j+1]),prod))
        ls.append(pref+f'simp only [rowRule,weights{num} x _ hx,render,embed,scale,Matrix.cons_val]')
        pad='    ' if l>2 else '  '
        ls.append(pad+f'exact (by simpa only [interp,valueZero] using (checked (e := {ex}) (target := row_{num}.{fields[col]}) (by decide +kernel) hx))')
    return ls
first,last=map(int,sys.argv[1:3]) if len(sys.argv)>2 else (0,len(seq))
out=sys.argv[3] if len(sys.argv)>3 else 'CheckedNodes'
pred=sys.argv[4] if len(sys.argv)>4 else 'NodeCertification'
lines=['import '+pred,'',setup()]
for v in seq[first:last]: lines+=lemma(nodes[v],v)+['']
lines+=['end A181199.CertifiedPathOracle','']
(root/(out+'.lean')).write_text('\n'.join(lines))
