# Erdős 287 · A sharper bound for the four- and five-factor strata of R2.H2

Write $x=2N$. Let $B_k(N)$ count primes $\lfloor(N+2)/2\rfloor\le q\le N$ for which $2q-1$ has exactly $k$ prime factors, counted with multiplicity, all greater than $x^{1/6}$, with at least one at most $x^{1/3}$. Then

$$
 \limsup_{N\to\infty}\frac{\log^2N}{N}\big(B_4(N)+B_5(N)\big)<1.187159.
$$

The earlier upper bound was $1.195$. A complementary upper bound of $0.012841$ for the normalized limsup of $B_2+B_3$ would suffice for the full $6/5$ bound. Those two strata remain open at that precision. For large $N$ these four strata exhaust H2, since six factors greater than $x^{1/6}$ would have product greater than $x$, and a single transition prime cannot reach $N$.

## From the prime count to the integrals

For $k=4,5$ the transition-prime condition is automatic. Order the factors $p_1\le\cdots\le p_k$, with repetitions allowed, and set $u=\prod_{i<k}p_i$. Then $up_{k-1}\le x$ and $u\le x^{(k-1)/k}$. Write $p_k=2m+1$. Both $2m+1$ and $um+(u+1)/2=q$ are prime. The dyadic restriction on $q$ places $m$ in an interval with $Y+O(1)$ integers, $Y=N/(2u)\gg x^{1/k}$. For an upper bound we now drop $p_k\ge p_{k-1}$ in this inner count.

Take $Q=\lfloor\sqrt Y/\log Y\rfloor$. Both prime values exceed $Q$ for all large $N$, uniformly in $u$, since $2q-1\ge N$ and $p_k\ge N/u$. For odd $\ell\nmid u$ the pair excludes two distinct classes modulo $\ell$, by its determinant one. For $\ell=2$ or $\ell\mid u$ it excludes one. Applying Montgomery's large sieve to this translated interval gives an upper bound $(Y+O(1)+Q^2)/G_u(Q)$, with $G_u(Q)=\sum_{d\le Q}\mu^2(d)\prod_{\ell\mid d}\nu_u(\ell)/(\ell-\nu_u(\ell))$ and $\nu_u$ the stated counts. See [Croot and Elsholtz, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf).

In the model $u=1$, the Dirichlet series of the summand is $\zeta(1+s)^2H(s)$. The local factors of $H$ are $(1+h(\ell)\ell^{-s})(1-\ell^{-1-s})^2$, with $h(2)=1$ and $h(\ell)=2/(\ell-2)$ for odd primes. The coefficients are absolutely summable at zero, since $h(\ell)-2/\ell=O(1/\ell^2)$ and the other nonconstant local coefficients are $O(1/\ell^2)$. Also $H(0)=1/(2C_2)$, where $C_2=\prod_{\ell>2}(1-1/(\ell-1)^2)$. Convolving with $\tau(n)/n$ and using $\sum_{n\le z}\tau(n)/n\sim\frac12\log^2z$ gives $G_1(Q)\sim\log^2 Q/(4C_2)$. The contribution to $G_1(Q)$ of multiples of any $p\mid u$ is at most $h(p)G_1(Q)$. There are at most four such primes, each greater than $x^{1/6}$. Thus $G_u(Q)\ge(1-O(x^{-1/6}))G_1(Q)$. The resulting bound for fixed $u$ is $(8C_2+o(1))N/(u\log^2Y)$, uniformly over the outer sum.

Put $t_i=\log p_i/\log x$ for $i<k$, and $t_k=1-\sum_{i<k}t_i$. The outer tuples belong to the simplex $D_k$ given by $1/6\le t_1\le\cdots\le t_k$, with $\sum_i t_i=1$. Here $\log Y=t_k\log x-\log4$ and $t_k\ge1/k$. On $[1/6,1]$, Mertens' reciprocal-prime estimate gives weak convergence of $\sum_{x^{1/6}\le p\le x}\delta_{\log p/\log x}/p$ to $dt/t$. Taking product measures, the simplex boundary and the diagonals have zero limiting measure. Therefore

$$
 \limsup_{N\to\infty}\frac{\log^2N}{N}B_k(N)
 \le 8C_2 I_k,\qquad
 I_k=\int_{D_k}\frac{dt_1\cdots dt_{k-1}}{t_k\prod_{i=1}^k t_i}.
$$

## Exact integration bounds

In the first $k-1$ coordinates the volume is $V_k=(1-k/6)^{k-1}/[(k-1)!\,k!]$, by permutation symmetry of the shifted simplex. Its $j$-th vertex has $k-j$ entries equal to $1/6$ and $j$ entries equal to $1/6+(1-k/6)/j$. Indeed the nonnegative ordered coordinate gaps, including $t_1-1/6$, satisfy a single weighted-sum constraint. The integrand is convex, because its logarithm is a sum of convex negative logarithms. On each simplex its mean lies between its value at the centroid and the arithmetic mean of its vertex values, by Jensen's inequality and affine interpolation.

Bisect a longest edge in the full $k$-coordinate Euclidean metric at each step. The children have equal volume in the first $k-1$ coordinates. After depth $h$, the certificate sums exact rational values over the $2^h$ leaves, retaining vertex multiplicities. No individual sample is rounded. For $C_2$, the product $P$ over odd primes up to $L=10000$ gives $(L-1)P/L\le C_2\le P$. The lower bound follows by multiplying the tail factors over *every integer* $n>L$, whose product telescopes to $(L-1)/L$.

| Sieve integral constant | Centroid depth | Vertex depth | Lower bound | Upper bound |
|---|---:|---:|---:|---:|
| $8C_2I_4$ | 10 | 16 | 1.167450 | 1.168038 |
| $8C_2I_5$ | 8 | 12 | 0.019093 | 0.019122 |
| $8C_2(I_4+I_5)$ | | | 1.186544 | 1.187159 |

The sum is bounded before rounding. Its lower endpoint describes the integral used by this sieve. It gives no lower bound for the prime count. Even perfect integration can improve the displayed upper constant by less than $0.000615$ with this same sieve majorant.

Run the [accompanying dependency-free certificate](./h2_cubature.cjs) with `node h2_cubature.cjs`. Exact integer comparisons verify both endpoints of the combined interval. This AI-assisted note gives a paper proof of the analytic reduction. Lean verification of this estimate remains open.
