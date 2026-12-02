"""Export exact integer numerator and denominator coefficients for 314 pinned paths."""
import argparse
from fractions import Fraction
from functools import reduce
from math import gcd,lcm
from pathlib import Path
import runpy,sys,tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('certificate',type=Path)
parser.add_argument('destination',type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as temp:
    sys.argv=[str(here/'generate_path_dag.py'),str(args.certificate),str(Path(temp)/'PathDAG.lean')]
    dag=runpy.run_path(str(here/'generate_path_dag.py'))
cert=dag['cert'];nodes=dag['nodes'];lit=dag['literal']
K,X=cert.field('x',cert.s.QQ); evalHeight,path=cert.evaluator(X+7,K.one)

def coeffs(poly):
    if not poly:return []
    terms=poly.to_dict()
    return [Fraction(str(terms.get((i,),0))) for i in range(max(k[0] for k in terms)+1)]

def integer_pair(f):
    ns,ds=coeffs(f.numer),coeffs(f.denom)
    den=lcm(*(z.denominator for z in ns+ds))
    ns=[int(z*den) for z in ns];ds=[int(z*den) for z in ds]
    g=reduce(gcd,ns+ds)
    if ds[0]<0:g=-g
    ns=[v//g for v in ns];ds=[v//g for v in ds]
    assert ds[0]>0 and all(k>=0 for k in ds)
    return ns,ds

def fraction_term(f):
    n,d=integer_pair(f)
    return '⟨'+lit(n)+','+lit(d)+'⟩'

if __name__ in ('__main__','<run_path>'):
    lines=['''import RationalPathCheck

/-! Candidate coordinate rows for the 314 normalized pinned paths. Each rational
function is a quotient of integer polynomials, in ascending degree in x=n−7.
The defining data are checked separately against the recursive path expressions. -/
namespace A181199.PathOracle
open A181199.RationalPathCheck
structure QRow where
  unit : Fraction
  three : Fraction
  five : Fraction
noncomputable def evaluate (x b3 b5 : ℝ) (r : QRow) :=
  value x r.unit+b3*value x r.three+b5*value x r.five
''']
    ordered=sorted(nodes,key=nodes.get)
    for v in ordered:
        lines.append(f'def row_{nodes[v]} : QRow := ⟨'+','.join(fraction_term(q) for q in path(v))+'⟩')
    lines+=['','def oracle : List ℤ → QRow']
    for v in ordered:lines.append(f'  | {lit(v)} => row_{nodes[v]}')
    lines+=['  | _ => ⟨⟨[],[1]⟩,⟨[],[1]⟩,⟨[],[1]⟩⟩','','end A181199.PathOracle','']
    args.destination.write_text('\n'.join(lines))
    print('Wrote',args.destination,args.destination.stat().st_size,flush=True)
