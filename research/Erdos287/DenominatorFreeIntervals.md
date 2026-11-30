# Intervals free of denominators from possible counterexamples to Erdős Problem 287

Consider a representation $1=\sum_{i=1}^k1/n_i$ by distinct integers $1<n_1<\cdots<n_k=M$, with $k\ge2$. Call it exceptional if every consecutive gap is at most two. Let $E_M$ and $E_k$ be the sets of maxima and lengths of exceptional representations, and let $E_D$ contain every denominator in every such representation.

**Theorem.** There is an absolute $c>0$ such that, for every sufficiently large real $X$, the interval $[X,X\log X]$ contains a closed interval $[Y,Y(\log X)^c]$ disjoint from $E_M\cup E_k\cup E_D$.

The location $Y$ may depend on $X$. The assertion gives a growing multiplicative interval at every sufficiently large starting scale. For any integer $d$ inside that interval, every representation containing $d$ has a consecutive gap of at least three, even if its smallest and largest denominators both lie outside the interval. Whether any exceptional representation exists remains open. [Original problem](https://www.erdosproblems.com/287)

### Two consecutive forbidden denominators

For an integer $B\ge1$, put $L=\operatorname{lcm}(1,\ldots,B)$. Suppose a prime $p>BL$ satisfies $M/p\le B$. No denominator of a representation with maximum $M$ can be divisible by $p$. Indeed, such denominators have the form $jp$ with $j\le B<p$. Multiply the reciprocal identity by $pL$ and reduce modulo $p$ in the rationals with denominator coprime to $p$. If any such terms occur, their contribution is a positive integer $\sum_jL/j\le BL<p$, whereas every other term and the right-hand side vanish modulo $p$.

Suppose both $t$ and $t+1$ are forbidden and $t<M<et$. Since $\sum_{d=t+1}^M 1/d<\log(M/t)<1$, some denominator lies below $t$. The maximum must exceed $t+1$, so the representation has a gap of at least three.

### Excluding a configuration of occupied cells

Fix $\delta=1/100$. Call an integer $i$ occupied if $[e^{\delta i},e^{\delta(i+1)})$ meets $E_M$. Maynard's Theorem 3.4, with $m=2$, $\varepsilon=1/100$ and interval length $x$, supplies a fixed $K$ such that any admissible $K$ distinct linear forms $an+1$ with positive $a\ll(\log x)^{100}$ take at least two prime values at a common integer $n\in[x,2x]$ for sufficiently large $x$, uniformly in the forms. We may take $K\ge3$ by applying the theorem to a subset if necessary. [Maynard, *Dense clusters of primes in subsets*, Theorem 3.4](https://doi.org/10.1112/S0010437X16007296)

There are fixed integers $D,H$ with the following property. In $[J,J+w]$, for sufficiently large $J$ and $w\le(\log J)/(2D)$, the cells $v,v-h_1,\ldots,v-h_{K-2}$ cannot all be occupied if $h_1\ge H$ and $h_{i+1}\ge D h_i$. Set $h_0=0$ and add the auxiliary distance $h_{K-1}=D h_{K-2}$, so $h_{K-1}\le(\log J)/2$.

Start with $S_1=\{1\}$. For $1\le i<K$, let $Q_i$ be the least common multiple of $S_i$ and its positive pairwise differences. Put

$$
U_i=Q_i\left\lceil e^{\delta h_i}/Q_i\right\rceil,\qquad
S_{i+1}=\{U_i\}\cup\{U_i+s:s\in S_i\}.
$$

At each step old differences survive translation, and each new difference $s$ divides $U_i$. Induction gives $|S_i|=i$ and $b-a\mid a,b$ whenever $a<b$ belong to $S_i$. Each difference in $S_K$ belongs to some $S_{j+1}$ with $0\le j\le K-2$. This is the divisibility construction used in the Heath-Brown lemma in Ford's sieve notes, with translations chosen to control size. [Ford, *Sieve Methods*, §7.5](https://ford126.web.illinois.edu/sieve2023.pdf)

Writing $P=K(K+1)/2$, choose $D>2P+2$ and then $H$ sufficiently large. Uniformly for $s\in S_{i+1}$ we have $0\le\log s-\delta h_i\le1/200$. For the induction, $Q_i\le(2e^{\delta h_{i-1}})^P$, since there are at most $P$ entries and differences. Rounding and translation together add at most $Q_i+\max S_i$ to $e^{\delta h_i}$. The ratio of this error to $e^{\delta h_i}$ is at most $e^{1/200}-1$ by the separation and choice of $H$; the first step has $Q_1=1$.

Take $x=\exp(\delta v-2\delta h_{K-1}-0.85)$. The forms $an+1$, $a\in S_K$, are admissible since $n=0$ avoids every prime locally. Also $\log x\sim\delta J$ and $\max S_K\le 2J^{\delta/2}$. Maynard supplies primes $p=an+1$, $q=bn+1$ with $a<b$. For $h=b-a\in S_{j+1}$ the integers

$$
t=(a/h)q,\qquad t+1=(b/h)p
$$

are consecutive. The size control gives $|\log(ab/h)-\delta(2h_{K-1}-h_j)|\le3/200$. Using $1\le n/x\le2$ and $t=(ab/h)n(1+1/(bn))$ gives $-0.87\le\log t-\delta(v-h_j)\le-0.13$ for large $J$. Occupancy of this cell yields $M\in E_M$ with $t<M<et$. For $B=3\max S_K$ we have $M/q<ea/h\le B$ and $M/p<eb/h\le B$. Moreover $\log(BB!)=O(J^{\delta/2}\log J)=o(J)$, so $p,q>B\operatorname{lcm}(1,\ldots,B)$. The two forbidden denominators contradict exceptionality. This proves the exclusion; the auxiliary distance never needs an occupied cell.

The argument uses the freedom to select a different exceptional maximum for each possible prime pair. Once Maynard's theorem selects a pair, its difference identifies a cell and occupancy provides the required maximum there. This order of quantifiers avoids any need to prescribe which two of the linear forms take prime values.

### A long run of empty cells

Choose an integer $R\ge2D+4$. For large $w$ as above set $s=\lfloor w/(4R^{K-3})\rfloor$ and $b=J+\lfloor3w/4\rfloor$. Consider the integer intervals of length $\lfloor s/4\rfloor$ cells starting at $b$ and at $b-R^i s$, $0\le i\le K-3$. All are in $[J,J+w]$. If each contained an occupied cell, choose one from each and use the point near $b$ as $v$. The distances from $v$ lie within $s/4$ of $s,Rs,\ldots,R^{K-3}s$. The first exceeds $H$ for large $w$, and each successive ratio is at least $(R-1/4)/(1+1/4)>D$. The exclusion therefore gives a consecutive run of $\gg w$ empty cells, uniformly in $J$.

The same exclusion bounds the number of occupied cells in the window by $O((1+\log w)^{K-3})$ for $w\ge1$. To see this, write $F_j(w)$ for the maximum size of a set of integer indices of diameter at most $w$ avoiding an anchor with $j$ distances as above. We have $F_1(w)\le H$ by comparing the extreme points. For $j\ge2$, remove the points within distance $H-1$ of the minimum $y$. Group the remaining points according to their distance from $y$, using intervals $[T,(1+1/(2D))T)$ with geometrically increasing $T$. In each group an anchor with $j-1$ distances could be extended by $y$, since each within-group distance is at most $T/(2D)$. Each group therefore contributes at most $F_{j-1}(w)$ points. The number of groups is $O_D(1+\log w)$, which gives the stated bound by induction at $j=K-2$.

Finally take $J=\lceil\log X/\delta\rceil$ and $w=\lfloor\log J/(2D)\rfloor$. The whole cell window lies in $[X,X\log X]$ for large $X$, and its empty run has logarithmic length $\gg\log\log X$. In an exceptional representation,

$$
\log(M/n_1)=\sum_{i<k}\log(n_{i+1}/n_i)
\le\sum_{i<k}(n_{i+1}-n_i)/n_i<2.
$$

Thus $d\le M<e^2d$ for every denominator $d$. Also $k<M<3k$, since $n_1<k$ and $M\le n_1+2(k-1)$. Remove logarithmic length $3$ from the right end of the empty run. An exceptional denominator or length in the remaining closed interval would force an exceptional maximum inside the original run. Its remaining logarithmic length still exceeds $c\log\log X$ for a fixed $c>0$ and sufficiently large $X$, as claimed.

This AI-assisted research note presents a paper argument. The interval theorem has not been formalized in Lean.
