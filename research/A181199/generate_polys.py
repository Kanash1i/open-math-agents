"""Export flat integer polynomials from minimumnz's rational-function certificate."""
import argparse
import hashlib

import importlib.util
from math import prod
from pathlib import Path
import sympy as s


def generate(source, destination):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != "fa3e1829a90525160fd1d9db9954ab4fc156b8ebe8ea89e929ca5adf7b92ce4b":
        raise ValueError("Unexpected version of the upstream tableau certificate")
    spec = importlib.util.spec_from_file_location("tableau_certificate", source)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    n = original.n
    x = s.Symbol("x")
    field, width = original.field("n", s.QQ)
    evaluate, _ = original.evaluator(width, field.one)
    rows = {}
    for height, shift in [(3,0),(3,1),(5,0),(5,1),(5,2),(5,3)]:
        row = evaluate(height,shift,original.terms(height))
        ratio = prod(height*width+j for j in range(1,height*shift+1))
        rows[f"height{height}shift{shift}"] = [s.cancel((r*ratio).as_expr()) for r in row]
    normal = [s.lcm([s.denom(row[i]) for row in rows.values()]) for i in range(3)]
    def flat(expr):
        poly = s.Poly(expr.subs(n,x+7),x,domain=s.ZZ)
        coeffs = list(reversed(poly.all_coeffs())) if poly else []
        return "[" + ", ".join(str(a) for a in coeffs) + "]"
    def wrap(text, width=110):
        import textwrap
        return "\n  ".join(textwrap.wrap(text,width=width,break_long_words=False,break_on_hyphens=False))
    out = ['import PolyArithmetic\n','/-! Integer certificates for the six normalized coordinate rows of minimumnz.\nThe variable is x = n - 7. Every row is multiplied columnwise by the same three\ncommon denominators. Lists give coefficients in ascending powers of x. -/\n',
           'namespace A181199.Coefficients\n\nvariable {R : Type*} [CommRing R]\n','set_option maxRecDepth 20000\n']
    for i,D in enumerate(normal):
        out.append(f'def den{i} : Poly :=\n  {wrap(flat(D))}\n')
    out.append('def unitRow : Row := ⟨den0, [], []⟩\ndef zeroRow : Row := ⟨[], [], []⟩\n')
    for name,row in rows.items():
        polys=[flat(s.cancel(e*d)) for e,d in zip(row,normal)]
        out.append(f'def {name} : Row :=\n  ⟨'+',\n  '.join(wrap(p) for p in polys)+'⟩\n')
    ops={f'p{i}' : P for i,P in enumerate(original.source_operator())}
    alpha=24*(n+1)**4*(2*n-1)**2*(2*n+1)**2*(3*n+1)*(3*n+2)*(4*n-1)*(4*n+1)*(4*n+3)
    beta=12608*n**9+55376*n**8+107088*n**7+131892*n**6+126792*n**5+58923*n**4+463*n**3-7385*n**2-1791*n-126
    gamma=-4*(n+1)**2*(2*n-1)*(2*n+1)*(25216*n**8+9888*n**7-14496*n**6+11208*n**5+23832*n**4+7383*n**3-1522*n**2-939*n-90)
    ops.update({'mixedA':alpha,'mixedB':-beta,'mixedC':-gamma,'sunA':2*(n+1)**2*(2*n-1)*(2*n+1),'sunB':-7*n-1})
    for name,P in ops.items():
        out.append(f'def {name} : Poly :=\n  {wrap(flat(P))}\n')
    out.extend(['''private theorem main_check :
    checkRows p0 p1 p2 p3 height5shift0 height5shift1 height5shift2 height5shift3 = true := by
  decide +kernel

private theorem mixed_check :
    checkRows mixedA (scale (-1) mixedA) mixedB mixedC
      height5shift1 height5shift0 unitRow height3shift0 = true := by
  decide +kernel

private theorem sun_check :
    checkRows sunA sunA sunB [] height3shift1 height3shift0 unitRow zeroRow = true := by
  decide +kernel

/-- The three symbolic coordinates cancel in the full degree-24, four-width recurrence. -/
theorem certificate_main (x a b c : R) :
    val x p0 * linearValue x a b c height5shift0 +
    val x p1 * linearValue x a b c height5shift1 +
    val x p2 * linearValue x a b c height5shift2 +
    val x p3 * linearValue x a b c height5shift3 = 0 :=
  checked_rows_sound main_check x a b c

/-- Mixed-height symbolic identity used in the desk's H2. -/
theorem certificate_mixed (x a b c : R) :
    val x mixedA * (linearValue x a b c height5shift1 - linearValue x a b c height5shift0) +
    val x mixedB * linearValue x a b c unitRow + val x mixedC * linearValue x a b c height3shift0 = 0 := by
  have h := checked_rows_sound mixed_check x a b c
  simp only [val_scale,Int.cast_neg,Int.cast_one,neg_mul] at h
  linear_combination h

/-- Companion symbolic identity for the three-row recurrence. -/
theorem certificate_sun (x a b c : R) :
    val x sunA * (linearValue x a b c height3shift1 + linearValue x a b c height3shift0) +
    val x sunB * linearValue x a b c unitRow = 0 := by
  have h := checked_rows_sound sun_check x a b c
  simp only [val,zero_mul,add_zero] at h
  linear_combination h

#print axioms certificate_main
#print axioms certificate_mixed
#print axioms certificate_sun
end A181199.Coefficients'''])
    destination.write_text("\n".join(out)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("destination",type=Path)
    args=parser.parse_args()
    generate(args.source,args.destination)
