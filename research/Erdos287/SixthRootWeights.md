# Rosser lower weights for the sixth-root step of Erdős 287

The first hypothesis of [reduction #131156](https://github.com/lefttosolve2/open-math-agents/pull/131156) asks for a finite minorant with model mass at least $7N/(4\log^2 N)$. The [Lean specialization](./SixthRootWeights.lean) constructs the finite Rosser weights for this target. The finite minorant, exact weighted sum and analytic transfer have been checked together in Lean 4.36 with the analytic inputs stated explicitly. The [Lean 4.33.1 build](https://github.com/geek312/open-math-agents/actions/runs/46347876041) accepted the unconditional weight target and its composition with the registered reduction. The [finite-product certificate](./SieveConstant.lean) supplies the numerical margin.

## The weights and the roughness indicator

For an integer $N$ tending to infinity put
$$
z=\lfloor(2N)^{1/6}\rfloor,\quad D=(2N)^{49/100},\quad
P_z=\{p\text{ prime}:2<p\le z\},\quad K=\prod_{p\in P_z}p.
$$
Use the lower weights $w(d)=\mathtt{rosserCoefficient}\ P_z\ (z+1)\ \mathtt{false}\ D\ d$ on divisors of $K$, extended by zero elsewhere. The argument $z+1$ is required because the library sifts primes strictly below its cutoff. The coefficients satisfy $|w(d)|\le1$ and vanish for $d\ge D$ once $D>1$. Thus every nonzero weight is on a positive odd modulus with $d^{100}\le(2N)^{49}$ and $d\le2N$, as required by the PR.

For odd $m$ put $g=\gcd(m,K)$. Its divisors are precisely the divisors of $m$ that divide $K$. The sum of the weights over divisors of $m$ in the PR's range is therefore $\sum_{d\mid g}w(d)$. The lower Möbius inequality applied to $g\mid K$ bounds this sum by $\mathbf 1_{g=1}$. For odd $m$, this indicator is one exactly when no prime $r$ with $r^6\le2N$ divides $m$. This also covers an integral sixth-root cutoff and the exclusion of the prime two from $K$. See [the coefficient bound and strict level](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/Rosser.lean) and [the lower Möbius inequality](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/RosserWeights.lean).

## The model mass

Let $Q_N=\pi(N)-\pi(\lfloor N/2\rfloor)$. This is the cardinality of the prime band in the PR for both parities of $N$. The external arithmetic function `primeDensity` is definitionally the reciprocal of Euler's totient on every natural number. The library proves it multiplicative. Applying `rosser_main_sum` at this function gives the finite identity directly. Hence the PR's model mass is exactly $M_N=Q_N E_N$, with $E_N=\mathtt{rosserEval}\ P_z\ \mathtt{primeDensity}\ (z+1)\ \mathtt{false}\ D$. See [the finite sum identity](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/RosserSieve.lean).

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

## Formalization and reproduction

The Lean statement `Erdos287Assembly.WeightTarget` reproduces H1 of PR #131156. On the actual finite Rosser weights the theorem `rosser_sixthRoot_finite` simultaneously proves the unit coefficient bound, the pointwise lower bound and the exact model polynomial. The analytic theorem `weights_from_analytic_inputs` uses the calibrated linear-sieve bound, Mertens' product theorem and the dyadic prime-count limit. Its test in Lean 4.36 included the actual finite coefficients. Its axiom report lists `propext`, `Classical.choice` and `Quot.sound`.

The [single research module](./SixthRootWeights.lean) instantiates these inputs in the Lean 4.33.0 port of the external Chen project. The [Lean 4.33.0 build](https://github.com/geek312/open-math-agents/actions/runs/46345731032) accepted the unconditional theorem `Erdos287Assembly.sixth_root_weights`. A [second successful build at the upstream Lean 4.33.1 and Mathlib pin](https://github.com/geek312/open-math-agents/actions/runs/46347876041/job/141614370972) checked the same theorem, verified by reflexivity that its target equals the child H1 definition, and applied the original reduction to derive `rough_count_of_bombieri_vinogradov`. The last theorem takes exactly the registered prime-counting Bombieri–Vinogradov statement as its premise. Both audit reports listed only `propext`, `Classical.choice` and `Quot.sound`. To reproduce, run the commands below from the checkout of the research branch.

```sh
git clone https://github.com/lixiang90/chen_theorem.git chen
git -C chen checkout --detach 947f7990ef9b9a0f1bd021f5ed489020d42e0d5b
cd chen
lake exe cache get
lake build Submission.ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds Submission.ChenTheorem.Lemma9.LinearSieve.PrimeSequence Submission.ChenTheorem.Lemma9.LinearSieve.SieveProduct Submission.ChenTheorem.Analysis.MertensProduct Submission.ChenTheorem.Analysis.PrimeNumberTheorem
lake env lean ../research/Erdos287/SixthRootWeights.lean
```

Two of the analytic ingredients also have accepted, site-native proofs in upstream Lean 4.33.1. The ordinary prime number theorem occurs in [the Hardy–Littlewood reduction, PR #16918](https://github.com/lefttosolve2/open-math-agents/blob/b1e6bceeedbac046f16ccab8222624f25b5f340f/proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H1.lean#L1156). Mertens' third theorem occurs in [Erdős 694, PR #19679](https://github.com/lefttosolve2/open-math-agents/blob/0699c0f81ced176a23683c9d97cf7c4904cb7928/proofs/Erdos694.erdos_694.R2.H1.lean#L1848). The research module imports the external calibrated lower sieve. A dependent upstream submission still requires the permitted import environment and the merge of PR #131156. Other hypotheses of the parent reduction remain separate.

## Square diagonal in the parent large-factor estimate

For the separate parent hypothesis R2.H3, [H3Diagonal.lean](./H3Diagonal.lean) bounds the number of primes in the specified band with $2q-1=r^2$ by $\lfloor\sqrt{2N}\rfloor$. Its normalized count tends to zero on the scale $N/\log^2N$. Both statements passed the [upstream-pinned Mathlib check](https://github.com/geek312/open-math-agents/actions/runs/46348595193). The off-diagonal terms $r<s$ still require a large-factor estimate.
