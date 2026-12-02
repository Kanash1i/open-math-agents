"""Generate the finite path proof from minimumnz's A181199 component expansion."""
from pathlib import Path
import argparse
import hashlib
import importlib.util

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('certificate', type=Path)
parser.add_argument('output', type=Path)
parser.add_argument('--height', type=int, choices=[3,5], default=5)
args = parser.parse_args()
assert hashlib.sha256(args.certificate.read_bytes()).hexdigest()=='fa3e1829a90525160fd1d9db9954ab4fc156b8ebe8ea89e929ca5adf7b92ce4b'
spec=importlib.util.spec_from_file_location('a181199_published_certificate',args.certificate)
cert=importlib.util.module_from_spec(spec);spec.loader.exec_module(cert)
lines=['''import PathExpression

/-! Generated, finite path-expression certificate for the signed component expansion
in minimumnz's A181199 proof. Coefficients are arithmetic expressions in the
reference width. Each triple carries the coordinates of 1, B₃ and B₅.
See generate_path_dag.py for the dependency construction. -/
namespace A181199.PathExpression.DAG
open A181199.PathExpression
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private abbrev threeBase : Shift := [-4,-4,-4]
private abbrev fiveBase : Shift := [-2,-2,-2,-2,-2]
''']
nodes={}
def literal(v):return '['+','.join(map(str,v))+']'
def coord(v,z='n'):return f'(node{nodes[v]} {z})'
def row(v,z='n'):return ('(embed '+coord(v,z)+')') if len(v)<=2 else coord(v,z)
def rhs(v):
    if len(v)<=2:return coord(v)
    return '(eval (P threeBase) (P fiveBase) '+coord(v)+')'
def ref(v):return f'(sound{nodes[v]} hn H)'
def expr_prod(a,b,z):
    if len(a)<=2 and len(b)<=2:return '(embed ('+coord(a,z)+' * '+coord(b,z)+'))'
    if len(a)<=2:return '(scale '+coord(a,z)+' '+coord(b,z)+')'
    assert len(b)<=2
    return '(scale '+coord(b,z)+' '+coord(a,z)+')'

def visit(v):
    global lines
    if v in nodes:return
    l=len(v); vec=l>=3
    if l==1: typ='single'
    elif v>v[::-1]:typ='rev';visit(v[::-1])
    elif l%2==1 and max(v)==l-7:typ='basis';assert min(v)==max(v)
    else:
        typ='raise';idx=v.index(max(v));p=list(v);p[idx]-=1;p=tuple(p)
        if l%2:visit(p)
        pairs=[]
        for j in range(l-1):
            a,b=list(p[:j+1]),list(p[j+1:]);a[-1]+=1;b[0]+=1
            a,b=tuple(a),tuple(b);visit(a);visit(b);pairs.append((a,b))
    num=len(nodes);nodes[v]=num
    if typ=='single':expr=f'single x ({v[0]})'
    elif typ=='rev':expr=coord(v[::-1],'x')
    elif typ=='basis':expr='baseThree' if l==3 else 'baseFive'
    else:
        if vec:
            parent=row(p,'x') if l%2 else '(embed 0)'
            parts=[expr_prod(a,b,'x') for a,b in pairs]
        else:
            parent='0'
            parts=[coord(a,'x')+' * '+coord(b,'x') for a,b in pairs]
        expr=('rowRule' if vec else 'rule')+f' x {literal(p)} {idx} {parent} !['+', '.join(parts)+']'
    lines.append(f'noncomputable def node{num} ({"_x" if typ=="basis" else "x"} : ℝ) : {"Row" if vec else "ℝ"} := {expr}')
    lines.append(f'private theorem sound{num} {{n : ℕ}} {{P : Shift → ℝ}} (hn : 7≤n) (H : Laws n P) : P {literal(v)} = {rhs(v)} := by')
    if typ=='single':
        lines.append(f'  exact H.one ({v[0]}) (by omega)')
    elif typ=='rev':
        lines.append(f'  exact (H.reverse {literal(v)} (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)).trans {ref(v[::-1])}')
    elif typ=='basis':
        lines[-1]=lines[-1].replace('(hn :','(_hn :').replace('(H :','(_H :')
        lines.append('  symm; exact '+('eval_three' if l==3 else 'eval_five')+' _ _')
    else:
        lines+=['  calc',f'    P {literal(v)} = _ := (congrArg P (by decide : {literal(v)} = bump {literal(p)} {idx})).trans (H.raise {literal(p)} {idx} (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))',
                '    _ = _ := by', '      rw [node'+str(num)+(', eval_rule]' if vec else ']'),
                '      apply congrArg₂ (rule (n:ℝ) '+literal(p)+' '+str(idx)+')']
        if l%2:lines.append('      · exact '+ref(p))
        elif vec:lines.append('      · exact (eval_embed _ _ _).symm')
        else:lines.append('      · rfl')
        lines+=['      · funext j','        fin_cases j']
        for jj,(a,b) in enumerate(pairs):
            if vec:
                target='eval (P threeBase) (P fiveBase) '+expr_prod(a,b,'n')
            else:target=coord(a)+' * '+coord(b)
            lines.append(f'        · change P (left {literal(p)} {jj}) * P (right {literal(p)} {jj}) = {target}')
            lines.append(f'          rw [show left {literal(p)} {jj}={literal(a)} by decide,show right {literal(p)} {jj}={literal(b)} by decide]')
            rw=[f'sound{nodes[a]} hn H']
            if a!=b:rw.append(f'sound{nodes[b]} hn H')
            if vec:rw.append('eval_embed' if len(a)<=2 and len(b)<=2 else 'eval_scale')
            lines.append('          rw ['+', '.join(rw)+']'+('; ring' if vec and len(a)>2 else ''))
    lines.append('')

roots=[]
for height in ([3] if args.height==3 else [3,5]):
    for shift in range(2 if height==3 else 4):
        cur=set()
        for parts in cert.terms(height):
            for typ,v in parts:
                p=tuple(shift-2+u for u in v)
                if typ=='p':cur.add(p)
                else:
                    for j in range(0,len(p),2):cur.add(p[j:]+p[:j])
        for v in sorted(cur,key=lambda v:(len(v),v)):visit(v)
        roots.append((height,shift,cur))
vs=sorted(nodes,key=nodes.get)
lines += ['''/-- All needed path shifts, including dependencies, with their three evaluated coordinates. -/
noncomputable def vertices (n : ℕ) : List (Shift × Row) :=''',
    '  ['+',\n   '.join(f'({literal(v)}, {row(v)})' for v in vs)+']','',
'''/-- Every generated arithmetic expression represents the corresponding path, once
the three elementary path identities have been established for the integral. -/
theorem vertices_correct {n : ℕ} {P : Shift → ℝ} (hn : 7≤n) (H : Laws n P) :
    ∀ e ∈ vertices n, P e.1 = eval (P threeBase) (P fiveBase) e.2 := by
  unfold vertices
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]''']
proofs=[(ref(v)+'.trans (eval_embed _ _ _).symm' if len(v)<=2 else ref(v)) for v in vs]
lines.append('  exact ⟨'+',\n    '.join(proofs)+',fun _ => True.intro⟩')
lines+=['','#print axioms vertices_correct','end A181199.PathExpression.DAG','']
args.output.write_text('\n'.join(lines))
print('vertices',len(nodes),'lines',len(lines),'bytes',args.output.stat().st_size)
