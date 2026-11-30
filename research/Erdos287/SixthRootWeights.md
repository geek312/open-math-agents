# Rosser lower weights for the sixth-root step of Erdős 287

The first hypothesis of [reduction #131156](https://github.com/lefttosolve2/open-math-agents/pull/131156) asks for a finite minorant with model mass at least $7N/(4\log^2 N)$. This note derives the hypothesis on paper using a general lower linear sieve and identifies the corresponding Lean declarations. The specialization and limit argument below have not been checked together in Lean. The [finite-product and numerical estimates](./SieveConstant.lean) are separately kernel-checked.

## The weights and the roughness indicator

For an integer $N$ tending to infinity put
$$
z=\lfloor(2N)^{1/6}\rfloor,\quad D=(2N)^{49/100},\quad
P_z=\{p\text{ prime}:2<p\le z\},\quad K=\prod_{p\in P_z}p.
$$
Use the lower weights $w(d)=\mathtt{rosserCoefficient}\ P_z\ (z+1)\ \mathtt{false}\ D\ d$ on divisors of $K$, extended by zero elsewhere. The argument $z+1$ is required because the library sifts primes strictly below its cutoff. The coefficients satisfy $|w(d)|\le1$ and vanish for $d\ge D$ once $D>1$. Thus every nonzero weight is on a positive odd modulus with $d^{100}\le(2N)^{49}$ and $d\le2N$, as required by the PR.

For odd $m$ put $g=\gcd(m,K)$. Its divisors are precisely the divisors of $m$ that divide $K$. The sum of the weights over divisors of $m$ in the PR's range is therefore $\sum_{d\mid g}w(d)$. The lower Möbius inequality applied to $g\mid K$ bounds this sum by $\mathbf 1_{g=1}$. For odd $m$, this indicator is one exactly when no prime $r$ with $r^6\le2N$ divides $m$. This also covers an integral sixth-root cutoff and the exclusion of the prime two from $K$. See [the coefficient bound and strict level](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/Rosser.lean) and [the lower Möbius inequality](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/RosserWeights.lean).

## The model mass

Let $Q_N=\pi(N)-\pi(\lfloor N/2\rfloor)$. This is the cardinality of the prime band in the PR for both parities of $N$. Because $K$ is squarefree, $\varphi(d)=\prod_{p\mid d}(p-1)$ for $d\mid K$. Apply the finite identity $\mathtt{rosser\_main\_sum}$ with the multiplicative arithmetic function $d\mapsto1/\varphi(d)$ (value zero at zero). On every prime of $P_z$ it equals the library's prime density $1/(p-1)$. The Rosser evaluation only samples this function at primes of $P_z$, by its expansion over prime strings. Hence the PR's model mass is exactly $M_N=Q_N E_N$, with $E_N=\mathtt{rosserEval}\ P_z\ \mathtt{primeDensity}\ (z+1)\ \mathtt{false}\ D$. See [the finite sum identity](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/RosserSieve.lean).

Define $s_N=\log D/\log(z+1)$. Since $\log(z+1)/\log N\to 1/6$, we have $s_N\to147/50$. In particular $29/10\le s_N\le3$ eventually. For every fixed $\varepsilon>0$, the calibrated lower Rosser bound on this compact interval gives, eventually,
$$
E_N\ \ge\ V_z\big(f(s_N)-\varepsilon\big),\qquad
V_z=\prod_{p\in P_z}\left(1-\frac1{p-1}\right),\qquad
f(s)=2e^\gamma\frac{\log(s-1)}s.
$$
The library theorem quantifies uniformly over the prime set for each sufficiently large real $D$, which permits both $P_z$ and $z$ to vary with $N$. See [eventually_rosser_lower_polynomial_calibrated](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/CalibratedRosserBounds.lean) and the [rounded power cutoff lemmas](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/PowerSieveCutoff.lean).

For $z\ge100$, define $T(z)=\prod_{p\in P_z}(1-1/(p-1)^2)$. The finite certificate gives $T(z)\ge327/500$. Factoring the local densities and restoring the factor at two yields
$$
V_z=2T(z)\prod_{p\le z,\ p\ {\rm prime}}(1-1/p).
$$
The ordinary prime number theorem gives $Q_N\sim N/(2\log N)$. Mertens' product theorem gives $\log z\prod_{p\le z}(1-1/p)\to e^{-\gamma}$. Take $0<\varepsilon<f(147/50)$, so that $f(s_N)-\varepsilon$ is eventually positive, apply the uniform lower bound on $T(z)$, then let $\varepsilon\downarrow0$. Since $\log N/\log z\to6$, we obtain
$$
\liminf_{N\to\infty}\frac{M_N}{N/\log^2 N}
\ \ge\ 12\,\frac{327}{500}\,\frac{\log(97/50)}{147/50}
\ >\ \frac{44}{25}\ >\ \frac74 .
$$
The strict numerical inequality follows from $\log(97/50)>331/500$. A strict liminf above $7/4$ gives the required eventual model bound. This argument uses only a uniform lower bound on the finite correction product. See [the Mertens product limit](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Analysis/MertensProduct.lean) and [the Lean certificate](./SieveConstant.lean).

## Formalization status

The checked reduction supplies the passage from the two stated hypotheses to the sixth-root prime count. The fork's certificate proves the finite factorization, the lower bound for $T(z)$, and the numerical margin. A standalone Lean proof of the first hypothesis still needs to connect the cutoff and gcd identities, the finite Rosser sum and the normalized asymptotic estimate in the environment admitted by the upstream checker. The linked external declarations are pinned to commit `11dcca8fc3ab340358503278c46d72aef072a6e7`. Proving this hypothesis would settle the sieve-weight part of the sixth-root branch. The parent reduction has additional hypotheses for Erdős 287.
