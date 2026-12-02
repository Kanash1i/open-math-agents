"""Generate and double-check certificates matching Volterra networks to path and cycle components."""
import argparse
import ast
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path

BASE = Path(__file__).resolve().parent

def original_terms(path, k):
    source = ast.parse(path.read_text())
    subset = [node for node in source.body if isinstance(node, ast.FunctionDef)
              and node.name in {"terms", "matchings"}]
    local = {}
    exec(compile(ast.Module(subset, type_ignores=[]), str(path), "exec"), local)
    return local["terms"](k)

def endpoint_terms(k):
    def match(ids):
        if not ids:
            yield 1, ()
        for j in range(1, len(ids)):
            for sg,rest in match(ids[1:j]+ids[j+1:]):
                yield (-1)**(j-1)*sg, ((ids[0],ids[j]),)+rest
    totals = Counter()
    for sign, edges in match(tuple(range(k + k%2))):
        edges = [(i,j) for i,j in edges if j<k]
        for mask in range(2**len(edges)):
            chosen = tuple(e for j,e in enumerate(edges) if mask >> j & 1)
            totals[chosen] += sign*2**len(chosen)*(-1)**(len(edges)-len(chosen))
    return [(coeff,links) for links,coeff in sorted(totals.items()) if coeff]

LOW,HIGH=-1,-2
def raw_reduce(k, s, t):
    edges = [(i,j,0,0) for i,j in t]+[(k+i,k+j,0,0) for i,j in s]+[(k+i,i,1,0) for i in range(k)]
    for v in [k+j for i,j in s]+[i for i,j in t]+list(range(2*k)):
        incident = [e for e in edges if v in e[:2]]
        rest = [e for e in edges if v not in e[:2]]
        if len(incident)==1:
            a,b,q,m = incident[0]
            if a==v and b!=v: incident=[(LOW,b,q,m+1)]
            elif b==v and a!=v: incident=[(a,HIGH,q,m+1)]
        elif len(incident)==2:
            for (a,b,q,m),(c,d,r,l) in (incident,incident[::-1]):
                if b==v==c and a!=v and d!=v and ((q,m)==(0,0) or (r,l)==(0,0)):
                    incident=[(a,d,q+r,m+l+1)]
                    break
        edges = incident+rest
    if any(e[2]!=1 for e in edges): raise ValueError(edges)
    return [(a,b,m) for a,b,q,m in edges]

def generate_model(tag, offs):
    k=len(offs)
    if tag=='p':
        vs=[LOW,*range(k-1), HIGH if k%2 else LOW]
        return k-1,[(vs[i],vs[i+1],m) if i%2==0 else (vs[i+1],vs[i],m) for i,m in enumerate(offs)]
    if k==2:
        return 2,[(0,1,offs[0]),(0,1,offs[1])]
    if k==4:
        a,b,c,d=offs
        return 4,[(0,2,a),(1,3,c),(0,3,b),(1,2,d)]
    raise ValueError((tag,offs))

def classify_component(es):
    variables=tuple(sorted({a for i,j,_ in es for a in (i,j) if a>=0}))
    endpoints=[]
    adj=defaultdict(list)
    for idx,(a,b,m) in enumerate(es):
        for x in (a,b):
            if x<0: endpoints.append((idx,x))
            else: adj[x].append(idx)
    def traverse(e,start):
        seq=[];seen=set()
        while e not in seen:
            seen.add(e);a,b,m=es[e];seq.append(m)
            nxt=b if a==start else a
            options=[j for j in adj[nxt] if j not in seen]
            if not options: break
            start,e=nxt,options[0]
        if len(seq)!=len(es): raise ValueError((seq,es))
        return tuple(seq)
    if endpoints:
        tag='p'
        key=min(traverse(i,x) for i,x in endpoints)
    else:
        tag='c'
        sinks=sorted({b for a,b,_ in es})
        key=min(traverse(i,s) for s in sinks for i in adj[s])
    dim, template=generate_model(tag,key)
    assert dim==len(variables),(es,dim,variables)
    for flip in (False,True):
        for image in permutations(variables):
            def mapped(x):
                if x>=0: return image[x]
                if not flip: return x
                return HIGH if x==LOW else LOW
            moved=[(mapped(b),mapped(a),m) if flip else (mapped(a),mapped(b),m) for a,b,m in template]
            if Counter(moved)==Counter(es): return (tag,key),flip,image
    raise ValueError((es,key,template))

def witness(k, s, t):
    es=raw_reduce(k,s,t)
    remaining=set(range(len(es)))
    parts=[]
    while remaining:
        active=[remaining.pop()]; group=[]
        while active:
            i=active.pop(); group.append(es[i])
            vars={z for z in es[i][:2] if z>=0}
            new={j for j in remaining if vars.intersection(es[j][:2])}
            remaining-=new; active.extend(sorted(new))
        parts.append(classify_component(group))
    parts.sort(key=lambda r:r[0])
    key=tuple(p[0] for p in parts)
    flips=tuple(p[1] for p in parts)
    axes=tuple(j for p in parts for j in p[2])
    return key,flips,axes

def table(k):
    terms=endpoint_terms(k)
    counts=Counter()
    ws=[]
    for to,te in terms:
        row=[]
        for so,se in terms:
            key,flips,axes=witness(k,se,te)
            counts[key]+=to*so
            row.append((key,flips,axes))
        ws.append(row)
    return terms,counts,ws

def shape(c):
    name,ofs=c
    if name=='p': return '.path ['+','.join(map(str,ofs))+']'
    return ('.cycleTwo ' if len(ofs)==2 else '.cycleFour ')+' '.join(map(str,ofs))

def component_list(c):
    return '['+','.join(map(shape,c))+']'

def lean_vec(xs):
    return '!['+',\n  '.join(xs)+']'

def emit_data(k, output=BASE):
    nterms, counts, ws=table(k)
    n=len(nterms); m=len(counts); keys=sorted(counts); index={c:i for i,c in enumerate(keys)}
    cap='Five' if k==5 else 'Three'
    table_name='coeffTable' if k==5 else 'threeCoeffTable'
    terms_name='A181199.MatchingExpansion.terms' if k==5 else 'A181199.ThreeRows.terms'
    extra='\nimport ThreeRows' if k==3 else ''
    src=[f'import ClassificationTableCore{extra}',f'namespace A181199.ClassTable.{cap}',
        'open A181199.ClassTable',f'abbrev terms := {terms_name}',
        f'def shapes (i : Fin {m}) : List Shape := {table_name}[i.val].2',
        f'def weights (i : Fin {m}) : ℤ := {table_name}[i.val].1']
    for t,row in enumerate(ws):
        cells=[]
        for key,flips,axes in row:
            bits=list(flips)
            while bits and not bits[-1]: bits.pop()
            flags='['+','.join(str(b).lower() for b in bits)+']'
            labels='['+','.join(str(j) for j in axes)+']'
            cells.append(f'⟨{index[key]}, {flags}, {labels}⟩')
        src.append(f'def row{t} : Fin {n} → Witness {2*k} {m} := '+lean_vec(cells))
    src.append('def rows := '+lean_vec([f'row{i}' for i in range(n)]))
    src.append('def idx (t s : Fin '+str(n)+') : Fin '+str(m)+' := (rows t s).index')
    src.append(f'end A181199.ClassTable.{cap}')
    (output/f'ClassificationTableData{cap}.lean').write_text('\n\n'.join(src)+'\n')
    return n,m,cap

def emit_checks(k, output=BASE):
    n,m,cap=emit_data(k, output)
    table_name='coeffTable' if k==5 else 'threeCoeffTable'
    sum_name='A181199.Coefficients.matchingSum' if k==5 else 'A181199.ThreeRows.matchingSum'
    extra='\nimport WidthNormalization' if k==5 else ''
    stem=f'ClassificationTable{cap}'
    src=[f'import ClassificationTableData{cap}{extra}',
        '/-! Generated kernel checks for the individual reduced graphs and all signed coefficient totals. -/',
        f'namespace A181199.ClassTable.{cap}', 'open A181199.Networks Finset',
        'set_option maxRecDepth 10000\nset_option maxHeartbeats 0']
    for j in range(n):
        src.append(f'private theorem valid{j} : ∀ s : Fin {n}, Valid shapes (terms s) (terms {j}) (row{j} s) := by decide +kernel')
    src.append(f'theorem all_valid (t s : Fin {n}) : Valid shapes (terms s) (terms t) (rows t s) := by\n  fin_cases t\n'
               + '\n'.join(f'  · exact valid{j} s' for j in range(n)))
    src.append(f'theorem weights_correct (i : Fin {m}) : coefficient (fun j => (terms j).coeff) idx i = weights i := by\n'
               +'  fin_cases i <;> decide +kernel')
    src.append(f'''theorem sum_classes (n : ℕ) :
    {sum_name} n = ({table_name}.map (fun row => (row.1 : ℝ) * classValue n row.2)).sum := by
  let c (j : Fin {n}) := (terms j).coeff
  let F (i : Fin {m}) := classValue n (shapes i)
  calc
    _ = ∑ t, ∑ s, (c t : ℝ) * c s * F (idx t s) := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      have hit := valid_sound shapes (terms s) (terms t) (rows t s) (all_valid t s) n
      rw [value_raw] at hit
      exact congrArg (fun z => (c t : ℝ) * c s * z) hit
    _ = ∑ i, (coefficient c idx i : ℝ) * F i := aggregate c idx F
    _ = _ := by
      simp only [c,weights_correct,F]
      exact table_sum {table_name} n''')
    src.append(f'end A181199.ClassTable.{cap}')
    (output/f'{stem}.lean').write_text('\n\n'.join(src)+'\n')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path,help="minimumnz's published five-row-tableaux-certificate.py")
    parser.add_argument('--output',type=Path,default=BASE,help='directory for the four generated Lean modules')
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    for k in (3,5):
        ends,counts,_=table(k)
        reference=original_terms(args.certificate,k)
        if dict(counts)!=reference: raise ValueError(f'inconsistent class weights at height {k}')
        emit_checks(k,args.output)
        print(f'Height {k}: {len(ends)**2} signed terms, {len(counts)} classes.')
if __name__=='__main__':
    main()
