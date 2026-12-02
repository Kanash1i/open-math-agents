# A two-block pattern of Legendre symbols at consecutive primes

Research manuscript prepared by Kanash1i with OpenAI Codex assistance. The statement below is a proposed consequence of the partitioned sieve of Banks, Freiberg and Maynard, addressing two families in a conjecture of Pan and Sun. The two locally formalized ingredients are identified in the [project README](README.md).

## Statement

Let $p_n$ be the $n$th prime. Fix $m\ge1$ and signs $e,d\in\{-1,1\}$. There exists $C_m$ with the following property. Infinitely often there is a string of consecutive primes of diameter at most $C_m$ consisting of a left outside prime, an inner block of at least $m+1$ primes, and a right outside prime. For any two primes $P<Q$ in this string,

$$
\left(\frac{P}{Q}\right)=
\begin{cases}e& P,Q\text{ both belong to the inner block},\\-e&\text{otherwise},\end{cases}
\qquad
\left(\frac{Q}{P}\right)=d\left(\frac{P}{Q}\right).
$$

Taking the last $m+1$ inner primes and the right outside prime gives a fixed pattern on $m+2$ consecutive primes. All inner pairs have forward sign $e$, and the last prime has forward sign $-e$ with *each* inner prime. Taking the left outside prime and the first $m+1$ inner primes gives the other order. These are two specified families of matrices in Pan–Sun, Remark 1.4(b). The remark asks for every sign matrix. The proof below is a paper argument. The accompanying Lean file [AdjacentRuns.lean](AdjacentRuns.lean) proves the separate corollaries of Theorem 1.3 described at the end.

## 1. A fixed factor in the partitioned sieve

Use Banks, Freiberg and Maynard (BFM), *On limit points of the sequence of normalized prime gaps*, Theorem 4.3(i). In their notation, $W$ is the product of primes $p\le w=\epsilon\log X$ other than the possible exceptional prime $Z_{X^{4\epsilon}}$. Given the two equal-size partitions specified in (4.18), an admissible fixed tuple $h_1<\cdots<h_k$ satisfying (4.16)–(4.17), and a reduced tuple residue $b$ as in (4.19), the first partition has $M+1$ distinct parts containing a prime each at some $t\in(X,2X]$ with $t\equiv b\pmod W$. In fact, each selected part contains exactly one prime. We use only the lower bound on the number of occupied parts. [BFM, Theorem 4.3, pp. 10–11](https://arxiv.org/pdf/1404.5094#page=10)

We need the same assertion restricted to a chosen lift $t\equiv b'\pmod{Q}$, where $Q=2W$ and $b'\equiv b\pmod W$. For large $X$, $W$ is even by BFM (4.7)–(4.9), so $4\mid Q$. Here are the changes to their proof for this particular lift.

- Keep the same exceptional factor, functions, support parameters and sieve weights (4.22). The coprimality restrictions on the summation variables in Lemma 4.4 are identical since $\operatorname{rad} Q=W$. Also $\varphi(Q)/Q=\varphi(W)/W$, so the parameter $B$ and the Euler product in that lemma are unchanged.
- In Lemma 4.5(i), after expanding the square, the Chinese remainder count for pairwise coprime $D_i=[d_i,d'_i]$ gives $X/(Q\prod_i D_i)+O(1)$. Cases of incompatibility are the same since $b'+h_i$ is odd and coprime to $W$. The main term is halved and the total error $O(X^{2\delta+o(1)})$ is still negligible.
- In Lemma 4.5(ii), the prime-counting progression has modulus $Qr$, with $r=\prod_i D_i$ coprime to $WZ$. Its main term has $\varphi(Q)=2\varphi(W)$ in the denominator. For the error use BFM (4.10) with the **squarefree** base modulus $q_0=W$ and distribution parameter $2\epsilon$ for the presieve parameter $\epsilon$. This gives $q_0<X^{2\epsilon}$ and the excluded factor $Z_{X^{4\epsilon}}$ used in the sieve. The moduli being summed in (4.10) need only be multiples of $q_0$ and coprime to the excluded prime. The required moduli $2Wr$ satisfy these conditions. The map $r\mapsto2Wr$ is injective. BFM's Cauchy–Schwarz and divisor-function bounds therefore give the same logarithmic saving, up to fixed factors. In particular $1/\varphi(W)=2/\varphi(Q)$. Their bounds $W X^{2\delta}<X^\theta$ and $W X^{1/2-\delta}<X^\theta$, with $\theta<1/2$, have a fixed power margin by the strict choices $2\delta+2\epsilon<1/2$, $2\epsilon<\delta$. This accommodates the extra factor 2, including the moduli in part (iii).
- Lemma 4.5(iii) uses the same prime-count estimate after inserting an upper-bound sieve for the second prime. In the additional upper-bound sieve one may restrict its divisors $e,e'$, as well, to be coprime to $Z$. At a prime value, the support leaves only divisor 1, so this preserves the pointwise majorization. The factor excluded from the Euler product costs $1+o(1)$ by (4.9). Its support, coprimality and the bound for $\int (G')^2$ are unchanged. The right side is halved. Lemma 4.6 involves only the choice of the test function. The positivity argument proving 4.3(i) combines (i)–(iii), whose common prefactor is now $X/Q$ in place of $X/W$. Its strict positive margin is preserved. [BFM, (4.10), Lemmas 4.4–4.6 and deduction of Theorem 4.3](https://arxiv.org/pdf/1404.5094#page=8)

This is a fixed-factor extension of their proof. Applying the printed 4.3(i) alone suffices for the specified forward signs below, with a common reverse-sign multiplier selected by the resulting run. The lift supplies the additional quantifier allowing $d$ to be chosen in advance.

## 2. Prescribing signs on candidate pairs

Fix an integer $k$ and prescribe an arbitrary sign $c_{ij}$ on each ordered index pair $1\le i<j\le k$. We construct increasing fixed positive shifts $h_i$ and residue constraints on $t$ such that whenever both $P_i=t+h_i$ and $P_j=t+h_j$ are primes in our interval, $(P_i/P_j)=c_{ij}$.

Choose a distinct odd prime $\ell_{ij}>2k+1$ for each pair. Use the Chinese remainder theorem independently for each shift to impose the following congruences and then choose the representatives in increasing order.

1. Require $h_i\equiv4^i\pmod{4^{k+1}}$ and $h_i\equiv0\pmod p$ for each odd prime $p\le k$.
2. Modulo $\ell_{ij}^2$, prescribe $h_i\equiv0$, $h_j\equiv\ell_{ij}$, and assign the remaining shifts pairwise distinct residues from $1,\ldots,k-2$. Thus $\ell_{ij}$ occurs to exponent one in $h_j-h_i$ and divides no other pair difference.

The tuple is admissible. For $p\le k$ all shifts are zero modulo $p$, and for $p>k$ fewer than $p$ residues are occupied. For $i<j$, write $h_j-h_i=4^i u_{ij}$. The 2-adic congruences imply $u_{ij}>0$ and $u_{ij}\equiv3\pmod4$. With both $P_i,P_j$ prime and larger than all differences, the Jacobi reciprocity law gives

$$
\left(\frac{P_i}{P_j}\right)
=\left(\frac{-1}{P_j}\right)\left(\frac{u_{ij}}{P_j}\right)
=\left(\frac{P_j}{u_{ij}}\right).
$$

The sign from interchanging $u_{ij}$ and $P_j$ cancels the factor $(-1/P_j)$, and $4^i$ is a square. The expression on the right depends only on $t$ modulo the odd primes dividing $u_{ij}$.

First select a residue of $t$ modulo each odd prime dividing some difference other than the designated primes $\ell_{ij}$. Avoid all $-h_s$ modulo that prime, as admissibility permits. This fixes the contributions to every Jacobi symbol from these primes. Each denominator $u_{ij}$ contains exactly one designated prime, its own $\ell_{ij}$, to exponent one. At that prime select the quadratic character of $t+h_j$ to give the remaining sign needed for $c_{ij}$. Each character sign has $(\ell_{ij}-1)/2$ nonzero representatives. At most $k-2$ additional representatives are forbidden by the other shifts, since $h_i\equiv h_j\pmod {\ell_{ij}}$. The specified sign is therefore attainable independently for every pair.

To isolate the listed shifts, write $H=h_k-h_1$. For each integer $u\in[h_1,h_k]$ outside the tuple, choose a different prime $q_u$ larger than $h_k$ and larger than all designated primes. Impose $t\equiv-u\pmod{q_u}$. This leaves every $t+h_s$ a unit modulo $q_u$. Once $t$ is sufficiently large, $t+u$ is composite. All control primes are fixed as $X\to\infty$. From BFM (4.7)–(4.9) the optional excluded prime, if present, eventually exceeds each of them. For large $X$ they all divide $W$, all prime factors of pair differences are $\le w$, and $h_k\le X$. At each other odd prime dividing $W$ choose any residue avoiding the tuple. Finally, prescribe $t\equiv1\pmod4$ when $d=1$ and $t\equiv3\pmod4$ when $d=-1$. The Chinese remainder theorem produces the required residue modulo $Q$. All prime values of this tuple now belong to that same class modulo 4, so quadratic reciprocity gives $(P_j/P_i)=d(P_i/P_j)$. The pair-specific prime control refines the construction in Pan–Sun, §2. [Pan–Sun, Lemma 2.2 and proof of Theorem 1.3](https://arxiv.org/pdf/1406.5951#page=4)

## 3. Occupied blocks and consecutiveness

Put $L=16(m+1)$ and $M=17L+2$. Choose $k$ as large a multiple of $(8M+1)(8M^2+8M)$ as required by BFM. Partition the shifts in order into $8M+1=17(8L+1)$ equal-sized parts. Form 17 larger consecutive groups, each comprising $8L+1$ parts. Supply any equal-sized second partition as in BFM (4.18). Prescribe $c_{ij}=e$ for shifts in the same group and $c_{ij}=-e$ for shifts in different groups. Apply the preceding construction and the lifted partition theorem.

At least $M+1=17L+3$ distinct parts are occupied. If at most two groups had more than $m$ occupied parts, the total would be at most $2(8L+1)+15m<17L+3$. Thus at least three groups contain at least $m+1$ primes each. Select one such group having another such group on each side. Take all its prime values, the immediately previous prime and the immediately following prime. The covering congruences ensure that every prime in $[t+h_1,t+h_k]$ is a tuple value. The neighboring primes exist in this interval and belong to groups strictly to the left and to the right. Further prime values inside the selected group enlarge the inner block. Any intervening occupied group outside it supplies the nearest outside prime, whose group still differs from the inner group and from the other outside group. The prescribed signs therefore give the displayed matrix and the diameter is at most $H$. Taking $X\to\infty$ yields infinitely many different starts. The same shifts and $H$ work for all four choices of $e,d$.

## Scope and related work

Pan and Sun's Theorem 1.3 supplies constant ordered sign matrices at bounded diameter. Their Remark 1.4(b) asks for independently prescribed forward signs on every pair and a prescribed common ratio under reversing the pair. The block matrix displayed above is a nonconstant subfamily. Lau's related results concern prime residues modulo a *fixed* integer, where adjacent signs between two varying prime moduli are a different observable. A targeted literature search through 2 December 2026 located these sources and no paper explicitly stating the displayed subfamily. This establishes the scope of the search, not priority. [Pan–Sun, Theorem 1.3 and Remark 1.4](https://arxiv.org/pdf/1406.5951#page=2) · [Lau, *Residue class patterns of consecutive primes*](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/online/116587/residue-class-patterns-of-consecutive-primes)

Separately, the three theorems in [AdjacentRuns.lean](AdjacentRuns.lean) follow from Pan–Sun Theorem 1.3 and elementary arguments about sequences. They prove infinitely many copies of $e^m(-e)$ and $(-e)e^m$ for either chosen orientation. They also identify a homogeneous bounded-span core inside a two-sided maximal run, and all-pair homogeneous windows at whose boundary at least one incident edge has the opposite sign. These Lean results do not use the partitioned sieve. [Lean kernel check](adjacent-verification.txt)

Two further ingredients from the paper argument have separate kernel checks. [BoundaryIngredients.lean](BoundaryIngredients.lean) proves the quadratic reciprocity cancellation in Section 2 and the three-large-groups bound in Section 3. [Verification log](boundary-ingredients-verification.txt)
