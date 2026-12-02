# A finite test for periodic signed representations of Fibonacci numbers

Write $F_0=0,F_1=1$. For a real word $w:\mathbb Z/L\mathbb Z\to\mathbb R$ of positive period $L$, put
$$
 B_w(n)=\sum_{k=0}^n w(k)\binom nk,\qquad
 s=\#\{k\bmod L:w(k)\ne0\},\qquad d=\lceil L/2\rceil .
$$
A successful row is a **positive** integer $n$ with $B_w(n)=F_n$. The period need not be minimal. All bounds below count distinct row numbers. They do not bound the largest successful row.

## Theorem

1. If $5\nmid L$, every fixed word has at most $2L(d+1)$ successful rows, irrespective of its density.
2. If $5\mid L$, fix any one residue class modulo $2L$. Either every positive row in the class succeeds, or at most $d-1$ do. Thus $d$ successes at any distinct positive indices in that class certify the identity for its entire positive part.
3. For signed words with entries in $\{-1,0,1\}$, if $5\mid L$ and $5s<2L$, the total number of successful rows is at most $2L(d-1)$.

For example, at period $5$, three successes in one class modulo $10$ certify that class. A signed period-five word with only one occupied position succeeds on at most twenty positive rows in total by (3); the exact period-five theorem below confines all its successes to rows 1 through 5. The two global exception counts are upper bounds.

## Proof

Let $\zeta=\exp(2\pi i/L)$ and $W_j=\sum_{k=0}^{L-1}w(k)\zeta^{-jk}$. Finite Fourier inversion and the binomial theorem give
$$
 B_w(n)=L^{-1}\sum_{j=0}^{L-1}W_j(1+\zeta^j)^n.
$$
Fix $n\equiv r\pmod{2L}$. The term $j=0$ has base $2$. For $1\le j<L/2$, add the conjugate terms $j,L-j$, using
$$
 1+\zeta^j=\rho_j e^{\pi i j/L},\qquad \rho_j=2\cos(\pi j/L)>0.
$$
Their sum divided by $L$ is $A_j(r)\rho_j^n$, where $A_j(r)=2L^{-1}\operatorname{Re}(W_j e^{\pi i j r/L})$ is independent of $n$ on this class. At even $L$, the unpaired term $j=L/2$ vanishes for $n>0$. Consequently $B_w(n)$ is a combination of $d$ distinct positive bases, indexed by $0\le j<L/2$; cosine is strictly decreasing on this interval of angles.

Binet’s formula on the same class gives
$$
 F_n=\frac{\phi^n-(-1)^r(\phi^{-1})^n}{\sqrt 5},
 \qquad \phi=2\cos(\pi/5),\quad \phi^{-1}=2\cos(2\pi/5).
$$
Both coefficients are nonzero. The two bases occur among the $\rho_j$ precisely when $5\mid L$, at $j=L/5,\,2L/5$. Otherwise neither occurs.

A nonzero real sum of $t$ exponentials with distinct positive bases has at most $t-1$ distinct real zeros: order its logarithmic exponents, divide by the first exponential, and differentiate. The derivative has $t-1$ exponential terms with nonzero coefficients. Rolle’s theorem between consecutive zeros and induction give the assertion, starting with one nowhere-vanishing term.

When $5\nmid L$, $B_w(n)-F_n$ on the chosen class extends to a nonzero sum with at most $d+2$ terms. This bounds successes by $d+1$ on that class and proves (1) on summing over the $2L$ classes. When $5\mid L$, the extension has at most $d$ terms, so it vanishes identically or has at most $d-1$ zeros. This proves (2).

To exclude an identically successful class in (3), one may use the earlier periodic density obstruction. Here is also a direct argument. Write $m=\lfloor n/2\rfloor$. The known signed formula uses the period-five word $b$ with $+1$ at $m+[n\text{ even}]$, $-1$ at $m+2$, and zero elsewhere, all positions taken modulo five. Its row sum is $F_n$. The class $n\equiv r\bmod 2L$ fixes both signs and positions of $b$.

If all positive rows of this class succeed, every coefficient in the Fourier expansion above for $u=w-b$ vanishes, by the zero bound. Consequently
$$
  \sum_{k\bmod L}u(k)\cos\big(\pi j(r-2k)/L\big)=0
  \quad (0\le j<L/2).
$$
Let $G(k)=b(k)+b(r-k)$. This real, period-five function is symmetric about $r/2$. In the ordinary Fourier expansion of $b(k)$ modulo five, adding its reflection cancels the sine parts after centering the angle at $r/2$. Explicitly, for $h=1,2$, each frequency pair contributes a real multiple of $\cos(2\pi h(k-r/2)/5)$ to $G$. Together with the constant these are precisely the three displayed frequencies $j=0,L/5,2L/5$. Thus $\sum uG=0$.

For even $n=2m$, $G$ is $+1$ at $m\pm1$ and $-1$ at $m\pm2$. For odd $n=2m+1$, it is $+1$ at $m,m+1$ and $-1$ at $m-1,m+2$. In either case these four classes are distinct, $|G|\le1$, and $bG=1$ on precisely two classes modulo five. It follows that
$$
  s=\sum_{k\bmod L}|w(k)|\ \ge\ \sum_{k\bmod L}w(k)G(k)
    =\sum_{k\bmod L} b(k)G(k)=2L/5 .
$$
This contradicts $5s<2L$. Applying (2) to every class proves (3).

### Optimality of the finite test for real weights

Suppose $5\mid L$ and allow real entries in the word. For any $d-1$ prescribed, distinct positive indices in one class modulo $2L$, there is a real word whose successful rows in that class are **exactly** the prescribed ones.

Indeed, any single frequency $\rho_j^n$ on this class can be realized by the real word $k\mapsto\cos((2k-r)\pi j/L)$: expand its binomial transform using $(1+e^{2\pi i j/L})^n$ and take real parts. By linearity every combination of the $d$ frequencies is realized. Requiring such a combination to vanish on $d-1$ specified indices is a homogeneous linear system with fewer equations than unknowns. Take a nonzero solution. The exponential zero bound shows it has no further zeros. Add a word giving Fibonacci on the class and the result follows. Thus the threshold $d$ for unrestricted real entries cannot be reduced by one. [Explicit realization](Realization.lean) · [sharpness theorem](SharpPeriodicTest.lean)

## Exact signed-word classification at period five

For a word of period five with entries in $\{-1,0,1\}$, a single successful row $n\ge6$ certifies every positive row congruent to $n$ modulo 10. Thus rows 6 through 15 decide the entire tail, and rows 1 through 15 determine the full positive hit set. For example, the word with a positive sign at column residue 4 and a negative sign at residue 0 hits at rows 6 and 7. At these rows the respective sums are $15-1-6=8$ and $35-1-21=13$. It therefore hits throughout both classes. The starting index 6 is optimal. The word with a single $+1$ in position $4\bmod5$ hits at row 5. At row 15 its sum is $1365+5005+15=6385$, while $F_{15}=610$.

Here the restricted coefficients yield more information than the general zero bound. Write $D_t=B_w(r+10t)-F_{r+10t}$, with $1\le r\le10$. The three ten-step bases are $1024,\phi^{10},\phi^{-10}$. The latter pair has product 1 and sum 123. The recurrence is
$$
 D_{t+3}=1147D_{t+2}-125953D_{t+1}+1024D_t.
$$
Put $U_t=D_{t+2}-123D_{t+1}+D_t$, so $U_{t+1}=1024U_t$. If $D_1>0,\ D_2\ge D_1,\ U_1\ge0$, then $D_t>0$ for every $t\ge1$: induction preserves positivity, monotonicity and the sign of $U_t$. Apply the same argument to $-D$ for the opposite sign.

There are $3^5=243$ words and ten possible residues. For each of the 2,430 cases the integer certificate checks the following alternative. Either $D_0=D_1=D_2=0$, forcing the entire phase to vanish, or the positive or negative test above applies and $r\le5$ or $D_0\ne0$. The certificate verifies the residue-class binomial sums and Fibonacci values used for its four samples, through row 40. The induction applies to every later index. [Five-step recurrence](FiveStep.lean) · [finite certificate](FiveSignsData.lean) · [all positive rows](TernaryFive.lean)

### Which of the 243 words can succeed after row 5?

Exactly twenty words succeed at least once after row 5. Each has a single positive position $p$, a single negative position $q$ and zeros in the other three positions. Each of these words succeeds on precisely one even and one odd class modulo 10 from row 6 onward.

To see the structure, fix a successful phase $r$. The single-hit theorem gives equality throughout it. For $u=w-b$, where $b$ is the standard period-five Fibonacci word on that phase, all three cosine coefficients vanish, as in the proof of (3). Equivalently $u(k)+u(r-k)=0$ for each $k$: this symmetric function on the five residues has only the constant and the two centered cosine modes, all of whose coefficients vanish. Thus $w(k)+w(r-k)=G(k)$. The reflection has one fixed position, where $G=0$ forces $w=0$. Its two remaining orbits are pairs with sums $+1$ and $-1$. With entries restricted to $-1,0,1$, each pair has one zero, giving the claimed shape. Conversely, these reflection identities suffice on a phase by pairing binomial coefficients in columns $k$ and $n-k$.

For $n=2m$, the positive position $p$ must be at $m\pm1$, and the negative position $q$ at $m\pm2$, modulo five. The two possible centers $m=p+1,p-1$ allow respectively $q-p$ in $\{3,4\}$ and $\{1,2\}$, a partition of the four nonzero residues. Thus each pair $(p,q)$ works on exactly one even class modulo ten. For $n=2m+1$, the positive pair is $m,m+1$ and the negative pair is $m-1,m+2$. The choices $m=p,p-1$ now give $q-p$ in $\{4,2\}$ and $\{3,1\}$, so exactly one odd class works. There are $5\cdot4=20$ ordered pairs and $243-20=223$ remaining words. [Lean classification and uniqueness of both phases](SignedClassification.lean)

## Relation to earlier work

M. D. Hirschhorn's 1981 formula (2.4) already gives each modulo-five column sum using the three bases and their ten-step phases. Howard and Witt also studied these lacunary sums. Thus the spectrum and its induced recurrence already follow from earlier work. Our period-five contribution concerns all ternary words at once, including the last accidental hit and the classification from row 6 onward. [Hirschhorn, p. 374](https://www.mathstat.dal.ca/FQ/Scanned/19-4/hirschhorn.pdf#page=2) · [Howard–Witt](https://doi.org/10.1007/978-94-011-5020-0_22)

Dresden and Li established periodic weighted binomial identities. The OEIS entry of Felix Huber gives the signed representation and the conjecture for the minimum number of positions. The GitHub contributor @connoranderson’s public Lean reduction proves a *qualitative* obstruction for templates allowed to depend on the row: for each fixed period, even a template chosen anew on each row eventually cannot beat the standard term count. We do not claim that obstruction as new. The results here give explicit counts for one fixed word, an optimal sample count over real weights, and the sharp start at row 6 for signed words of period five. The finite Fourier filter, Binet formula and exponential zero bound are classical. No assertion about global publication priority is made. [Dresden–Li](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dresden/dresden26.html) · [OEIS A399743](https://oeis.org/A399743) · [fixed community reduction](https://github.com/lefttosolve2/open-math-agents/blob/6c078d7cc47f184ffe28561a4ca1ae11db0b9580/reductions/oeis-a399743.R1.lean)
