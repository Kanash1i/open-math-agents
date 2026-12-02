# Consecutive primes and Legendre symbols in Lean

For each positive integer $m$, the formalization gives a constant $C_m$ that works for all four ordered pairs of signs. For each sign pair there are infinitely many runs of $m+1$ consecutive primes of diameter at most $C_m$. Every earlier prime has the first prescribed Legendre symbol modulo every later prime, and the reverse symbol has the second prescribed sign. Hao Pan and Zhi-Wei Sun proved this in Theorem 1.3 of *Consecutive primes and Legendre symbols*, first posted in 2014 and published in *Acta Arithmetica* 190 (2019), 209–220. [Original paper, p. 2](https://arxiv.org/pdf/1406.5951#page=2)

| Lean declaration in [PanSun.lean](PanSun.lean) | Result |
| --- | --- |
| `PanSun.theorem_1_3` | The published bounded-diameter theorem for all four sign pairs, with one common bound. |
| `PanSun.remark_1_4a` | Simultaneously, every prime difference in a run is divisible exactly once by a prime exceeding $2m+1$. |
| `PanSun.marked_runs` | Given a threshold in advance, a single prime above it works for **every** difference in **every** selected run for all four choices of signs. Both this prime and the diameter bound are chosen before the signs. |

## Proof and provenance

Kanash1i prepared the Lean deduction with Codex assistance. We use the public Bombieri–Vinogradov and Maynard prime-cluster code assembled by xor2k in the A394059 submission. The source preserves that development’s attributions, including the Erdős 997 formalization and the OpenAI PrimeGaps code. The problem-specific proof starts after the prime-cluster theorem. [Fixed upstream source](https://github.com/lefttosolve2/open-math-agents/blob/c4a7aa814da74a71880280bd8d17f97a3c116d50/proofs/oeis-a394059.lean) · [Original A243901 submission branch](https://github.com/Kanash1i/open-math-agents/blob/e9483a3194b2d61c0e8eb5359989e226fc998478/proofs/oeis-a243901.lean)

For a cluster threshold $k$, put $L=\prod_{u=1}^k(4^u-1)$ and $Q=8L^2$. Use the offsets $Q4^i$ for $0\le i<k$. Congruences at auxiliary primes make every intervening offset composite, so a cluster gives consecutive primes. For two selected offsets the difference has the form $2(2L2^i)^2(4^{j-i}-1)$. The chosen residue of the base makes the odd factor have Jacobi symbol one at both endpoints. Quadratic reciprocity and the supplementary law at 2 then give the four sign pairs by taking the base equal to 1, 3, 5 or 7 modulo 8.

For the common-prime result, scale the offsets by a prime $P\equiv1\pmod4$ larger than the original width and the specified threshold. Place the endpoints in the residue class 1 modulo $P$. The unscaled differences are positive and smaller than $P$, so scaling inserts exactly one factor $P$ into every difference. Reciprocity makes its contribution to the endpoint symbols equal to one. The asserted uniformity follows from the order of the choices.

## Adjacent runs and a research manuscript

[AdjacentRuns.lean](AdjacentRuns.lean) proves three further consequences of Pan and Sun’s Theorem 1.3. For either orientation it proves the two adjacent-symbol patterns consisting of a long constant run and one opposite sign, with the opposite sign on either side. It also gives a bounded-diameter homogeneous core inside a maximal run and describes its boundary pairs. [Lean axiom audit](adjacent-verification.txt)

The [boundary-pattern manuscript](boundary-patterns.md) gives a paper argument for two nonconstant families of full Legendre-symbol matrices on consecutive primes, motivated by Pan and Sun’s Remark 1.4(b). Its analytic step adapts Banks, Freiberg and Maynard’s partitioned sieve to a prescribed class modulo $2W$. A complete Lean verification of this manuscript remains open. [BoundaryIngredients.lean](BoundaryIngredients.lean) verifies the Jacobi reciprocity calculation and the counting inequality for three occupied groups. [Lean axiom audit for these two ingredients](boundary-ingredients-verification.txt)

These additions were prepared by Kanash1i with OpenAI Codex assistance. The published prime-gap sieve is due to William D. Banks, Tristan Freiberg and James Maynard. The original constant-symbol theorem and the general matrix conjecture are due to Hao Pan and Zhi-Wei Sun. [BFM, Theorem 4.3](https://arxiv.org/abs/1404.5094) · [Pan and Sun, Theorem 1.3 and Remark 1.4](https://arxiv.org/abs/1406.5951)

## Reproduce

The file imports only Mathlib. In a checkout of Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run the following commands. The second command accepts the absolute path to the downloaded proof.

```sh
lake exe cache get
lake env lean /path/to/PanSun.lean
```

The three public declarations print their transitive axiom dependencies. Each reports only `propext`, `Classical.choice` and `Quot.sound`. [Verification log](verification.txt) · [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [License](LICENSE) · [Notice](NOTICE)


To compile the additional files, copy all three Lean sources to one directory and run the following from the pinned Lake project. The example anchors every path returned by Lake before changing directories.

```sh
proof_dir=/absolute/path/to/research/PanSun
lake env python3 - "$proof_dir" <<'PYRUN'
import os
from pathlib import Path
import subprocess
import sys

proof = Path(sys.argv[1]).resolve()
search = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(proof), *search]))
for name in ("PanSun", "AdjacentRuns", "BoundaryIngredients"):
    subprocess.run(["lean", "-o", name + ".olean", name + ".lean"], cwd=proof, env=env, check=True)
PYRUN
```
