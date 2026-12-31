# Can population reporter moments establish how many units are in band?

*A probability bound and exact counterexamples for a five-state feedback model*

Two populations of eight can have **identical reporter mean and variance** while just one member of the first and seven of the second have free concentration in the target band. The only difference between the members is when a change in binding capacity occurred. The conditions below even keep every individual a positive distance from the edge of the band.

This is a mathematical question about what an observation contains. The answer depends on the information available about the population. A carefully calibrated average can sometimes certify a large fraction in band. Yet for **every** finite list of continuous individual statistics, two populations with positive real mixture weights can give identical averages and have fractions arbitrarily close to zero and one. That can happen even if later statistics are selected using earlier answers. An independent bound on how densely switch times can cluster changes this conclusion. It permits a useful estimate from one average of individually transformed noisy scores.

## A decision with eight members

Let $y$ denote free concentration, $c$ occupied binding sites and $S=y+\beta c$ the reading in units of free response. The illustrative target is 2. A member is in band at the query time $T$ if $1.8\le y(T)\le2.2$. Here $\beta=1.5$. In the particular family constructed below, increasing the switch time increases $y(T)$ and decreases $S(T)$. Let $S_*$ denote the reading for the switch time giving $y(T)=1.8$. Define the signed difference

$$
z=S_*-S(T).
$$

In this family a nonnegative $z$ means in band. A negative $z$ means below 1.8. The upper edge is never exceeded. For $d=0.0025$, the following values are attained by [solutions of the full equations](PopulationChecks.lean) at one common $T$.

| Population | Individual values of $z$ | Mean of $S$ | Variance of $S$ | Fraction in band |
|---|---|---|---|---|
| A | 7 at $-d$, 1 at $7d$ | $S_*$ | $7d^2$ | 1/8 |
| B | 1 at $-7d$, 7 at $d$ | $S_*$ | $7d^2$ | 7/8 |

Every free level differs from 1.8 by at least $1/350$. Even knowing the reporter distances lie in $[d,7d]$ allows both extremes. Indeed, writing $I$ for the band indicator, we have $8dI-7d\le z\le8dI-d$ on that support. Since the mean of $z$ is zero, the fractions in the table are the [sharp lower and upper bounds](Population/Reporter.lean). The second moment does not improve them at this record. Equal weights on eight members allow only multiples of 1/8.

The same fractions can arise for a total reading with $\beta=1$, $d=1/80000$ and free clearance at least $1/20000$. This example uses a much smaller reporter scale. These are exact existence statements. Neither value of $d$ comes from measured data.

### What would resolve the example?

Suppose a calibrated individual score $\hat z$ has total absolute error at most $0.0005$, including any uncertainty in $S_*$. The [checked comparison](PopulationChecks.lean) for $\beta=1.5$ gives

$$
p=\mathbb E[r_{0.002}(\hat z)],\qquad
r_h(v)=\max\{0,\min\{1,v/h\}\},
$$

where $p$ is the true fraction in band. A score of at least $0.0025$ still gives one after the largest downward error. A score of at most $-0.0025$ gives zero even with the largest upward error. The clearance is extra information. At this error level the sign of each measured score also suffices. The ramp gives a continuous statistic with the same answer. The transformation must act on individual signals **before** averaging. A bulk mean alone cannot supply this statistic. The formal measurement model assigns a measured score to each possible switch time.

More generally, with error at most $e$ and any $h>0$, the [two averages](Population/Calibration.lean) bracket the fraction without assuming clearance.

$$
\mathbb E[r_h(\hat z-e)]\le p\le\mathbb E[r_h(\hat z+e+h)].
$$

If every $|z|\ge h+e$, one average of $r_h(\hat z)$ gives $p$. At $\beta=1+k$ with $k\ge0$, known free clearance $|y(T)-1.8|\ge b$ suffices whenever $b\ge0$ and $h+e\le b^2/14+kb$. A threshold conversion and its uncertainty require separate justification. The value 1.8 is a free concentration, generally different from $S_*$.

### A second example with direct free readings

Even the free mean and variance can leave large uncertainty. Suppose the free mean is 1.801 and the population standard deviation is 0.012. Assume no values in the open interval $(1.795,1.805)$, and an upper bound of 2.2. The [sharp range](Population/FreeBounds.lean) is 20% to 90%. Two equal-weight populations of ten attain the endpoints at the same $T$ as above. Their fractions are restricted to multiples of 1/10.

| Free levels at $T$ | Fraction |
|---|---|
| 8 at 1.795 and 2 at 1.825 | 20% |
| 1 at 1.765 and 9 at 1.805 | 90% |

The bounds follow by averaging two inequalities valid on the allowed support,

$$
0.04^2 I\le (y-1.765)^2,\qquad
0.03^2(1-I)\le (y-1.825)^2.
$$

The given moments put the two right-hand averages at 0.00144 and 0.00072 respectively. The support restriction is extra information.

## The model and timing assumptions

Each dimensionless trajectory starts at zero at time zero. All rate parameters are fixed. The capacity $L$ rises from 0 to 2 at time $\tau$. The state is continuous with the corresponding one-sided rate in each phase. Using $x$ for precursor and $z_1,z_2$ for controller pools, the [equations](SAIF/Model.lean) are

$$
\begin{aligned}
u&=\frac{3.16129\,(0.147261)}{0.147261+z_2},&
v&=y(L-c)-c,\\
x'&=u-x,& y'&=x-y-v,\\
z_1'&=2-8z_1z_2-0.03z_1,&
z_2'&=y-8z_1z_2-0.03z_2,\\
c'&=v-0.2c .
\end{aligned}
$$

The [resource theorem](SAIF/Resources.lean) establishes existence and physical uniqueness for every $\tau\in[0,100]$. Observations are instantaneous additive signals, with known common background and free-response scale. The hypothetical active pool is the free species. Time, signals and errors have no assumed conversion to physical units.

**The heterogeneous parameter is $\tau$ alone.** A population is a probability law on possible values of $\tau$. We average individual predictions using the **same weights** as the fraction of interest. Interpreting a weighted mean as a count fraction requires equal weights on individuals. Raw sums and volume-weighted averages need their own justification. Substitution of the average state into these equations generally fails because of terms such as $yc$ and $z_1z_2$. A moment of order two refers to a population of individual trajectories. Dispersion of bulk readings across replicates does not give that moment without a sampling and measurement model. A cross-time product refers to the same individual at the two times.

### Why there is a fixed decision time

A [pair of endpoint solutions](Readout/Hidden.lean) gives $0<l\le65$ and $T=l+0.05$ with $y_l(T)\le1.765$ and $1.835\le y_T(T)\le2.2$. The subscript indicates switch time. The [crossing proof](Population/Family.lean) gives one such window before any observations are chosen. As $\tau$ ranges over $[l,T]$, the terminal free level increases strictly and continuously. Thus every value in $[1.765,1.835]$ is attained. There is a unique switch time $\theta$ strictly inside this window at which the terminal free level equals 1.8. In the Lean statements this time is named `c`, while occupancy is state coordinate 4.

For the comparison take $a<b\le T$ with $T-a\le0.1$. Write $q=y+c$ and use the differences $Q=q_a-q_b$, $C=c_a-c_b$ and $D=y_b-y_a=C-Q$. The [short-time estimates](Sampling/Recent.lean) and [quadratic comparison](Sampling/OneReading.lean) give at $T$

$$
0\le Q\le C/5,\qquad D^2\le14Q .
$$

Equality of free levels would force $C(T)=0$. The occupancy history bound then gives zero occupancy for the earlier run throughout $[a,b]$. Its successive equations for occupancy, free level and precursor force zero precursor supply there, contradicting $u>0$. This proves [strict ordering](Population/Crossing.lean), including when the earlier switch is at startup.

For $\beta=1+k$ with $k\ge0$, the resulting [reporter comparison](Population/Signal.lean) is

$$
D^2/14+kD \le S_a(T)-S_b(T)=Q+kC\le(1+5k)D/4 .
$$

Continuity and the endpoint free margins 0.035 imply that all signed scores of magnitude at most $0.035^2/14+0.035k$ are attained. This gives the specific reporter examples above. The sign and quantitative bounds depend on this model and its recent changes.

## Exactly which fractions fit a calibrated mean?

Suppose three terminal readings are known exactly in the fixed window constructed above, for a common $\beta\ge1$. Let $A=S_T(T)$ be the unloaded value, $B=S_\theta(T)=S_*$ the threshold reading and $D=S_l(T)$ the earliest-change reading. Here $D$ denotes an endpoint signal. We have $A<B<D$. The possible readings of an in-band member fill $[A,B]$. Those of a failing member fill $(B,D]$.

For finite mixtures, given just a measured population mean $M$ with absolute error at most $e\ge0$, a proposed fraction $p\in[0,1]$ is [possible exactly when](Population/Feasibility.lean)

$$
\begin{aligned}
L_p &= pA+(1-p)B \le M+e, \\
U_p &= pB+(1-p)D \ge M-e,
\end{aligned}
$$

**with a strict first inequality whenever $p<1$.** For a population of known size $N\ge1$ with equal weights, use the same test for $p=i/N$ at each integer count $i$ from zero through $N$. At $M=B$ with zero error, every positive real fraction is possible with real mixture weights. For equal weights, every count from 1 through $N$ is possible. Zero is impossible in both cases. With a positive error budget around $M=B$, even zero is possible. Knowledge of a clearance or a second moment would be additional information.

To see necessity, average the possible signal ranges of the two groups. Strictness follows because each failure has signal strictly above $B$. For sufficiency choose the true mean $m=\min(U_p,M+e)$ and put $r=(m-L_p)/(U_p-L_p)$. The passing group can all have signal $A+r(B-A)$. Any failing group can all have signal $B+r(D-B)$ since then $r>0$. Continuity gives a switch time for each signal. Thus at most two distinct switch times suffice. This calculation uses exact calibration of all three endpoints and covers the mean's error alone.

## What a bulk mean can establish with only an unloaded reference

The [unloaded comparison](Population/Reference.lean) works in any recent window $[l,T]\subset[0,100]$ with $T-l\le0.1$. Assume all changes occur in that window. Let $f=y_T(T)$ be the level of a reference that is unloaded through the query. It shares the same parameters and start. There is no occupancy yet, so its reporter also reads $f$. Suppose $1.8<f\le2.2$ and $\beta=1+k\ge1$. Then

$$
(1-p)\left(\frac{(f-1.8)^2}{14}+k(f-1.8)\right)\le\mathbb E[S]-f .
$$

Indeed each run has $y(T)\le f$. Each failure is below 1.8, so the reporter comparison charges at least the factor in parentheses for that run. Other runs contribute a nonnegative difference. Averaging proves the bound for any finite mixture.

For example, consider the following sufficient conditions for **at least 90% in band**.

* The occupied response ratio is at least 1.5.
* The unloaded reading $F$ and population mean reading $M$ each have absolute error at most 0.0002, including sampling and calibration error.
* $1.83\le F\le2.19$ and $-0.0004\le M-F\le0.001$.

The [lower cutoff](Population/ReferenceEdge.lean) is a consistency check. Every true signal is at least the true reference, so a lower difference contradicts the assumptions. The true excess mean is at most 0.0014, and the factor multiplying $1-p$ is at least 0.0149. The proof includes a mixed population of 250 equally weighted trajectories that passes this test under all allowed errors with any ratio in $[1.50,1.51]$. One changes at $l$ and is below band. The other 249 change at $T$.

A [second example](Population/ReferenceEdge.lean) comes closer to the decision threshold. In a separate window of length 0.01 with $\beta=1.5$ and $f=1.8298$, 114 of 125 members are in band (91.2%). The other eleven have free level 1.7999. This population passes with favorable opposite measurement errors, $F-f=0.0002$ and $M-\mathbb E[S]=-0.0002$. The proof uses the sharper short-window estimate $Q\le0.0182C$, giving $S_\tau(T)-f\le0.529(f-y_\tau(T))$.

The test is sufficient. A failure of the upper cutoff can be inconclusive. The small error tolerance is illustrative. Its feasibility is not established. These deterministic inequalities supply no statistical confidence level.

## A noisy score when many switch times occur near the edge

A hard clearance can be unrealistic. Consider **any probability law** $\mu$ of switch times supported on the constructed window. This section changes the observations from a bulk signal to a population average of a transformation of each member's calibrated terminal score. Assume a measurable measured score $Z(\tau)$ with combined individual error $|Z-z|\le e$ almost surely. The average of the transformed scores is known exactly. The fraction $p$ is the probability of being in band at $T$.

A [timing estimate](Population/Timing.lean) for $\beta=1+k\ge1$ gives

$$
(k+0.0018)|\tau-\theta| \le |z| \le 5.2(k+0.2)|\tau-\theta|.
$$

The strictly positive coefficient even at $k=0$ uses the location of the crossing. The proof requires a minimum delay between the threshold change and the query. The endpoint free gaps and the speed bound of 5.2 per unit of change time put $\theta$ at least 0.006 from both ends of the window. Until the later of two changes, the earlier run accumulates occupancy at rate at least 2. The occupancy history estimate then preserves at least half the earlier difference. Comparing $\tau$ and $\theta$, both at $T$ and at $T-0.003$, the occupancy difference is at least $|\tau-\theta|$. At the earlier comparison the free gap is at least $0.8|\tau-\theta|$. The [delayed total comparison](Sampling/OneReading.lean) over the remaining 0.003 gives the coefficient 0.0018. The constants leave slack.

For $h>0$ form the centered ramp $r_{2h}(Z+h)$. Whenever $d\ge0$ satisfies $e+h\le(k+0.0018)d$, the [population bound](Population/Density.lean) is

$$
\left|\mathbb E_\mu[r_{2h}(Z+h)]-p\right|\le \mu((\theta-d,\theta+d)).
$$

Indeed outside that interval the measured score is either at least $h$ or at most $-h$, with the correct sign. Inside the interval the error is at most one. A density bounded by $H$ per unit of model time gives an upper bound $2Hd$ on the right. The cap is additional information on the distribution of switch times.

**Illustration.** Take $\beta=1.5$, $H=40$, $e=0.0002$, $h=0.00005$, and $d=0.0005$. The absolute fraction error is at most 0.04. A uniform timing law on the whole 0.05 window would have density 20. This illustration allows twice that height. The result allows switch times arbitrarily close to the threshold. A finite empirical population has point masses and cannot meet this density cap. The preceding local-mass bound still applies. The four-percentage-point example concerns an underlying timing law with no sampling uncertainty in the average.

### Why the error cannot generally vanish at a fixed positive tolerance

There is a [pair of bounded-density examples](Population/Rounding.lean) even if the **entire distribution of measured terminal scores** is known. Fix $0<r\le0.006$. Start with the timing window, remove $(\theta,\theta+r)$ for the first law or $(\theta-r,\theta)$ for the second, and assign uniform density on what remains. Both densities are at most 40. Use the same rule for every individual, replacing scores of magnitude at most $e=5.2(k+0.2)r$ by zero. The timing estimate shows both deleted intervals would have reported zero. The measured distributions agree exactly, but the second in-band probability exceeds the first by $r/(0.05-r)$.

With the same $\beta=1.5$ and $e=0.0002$ as above, $r=1/18200$ gives a fraction discrepancy of $1/909$. Any point estimate using only that measured distribution must err by at least $1/1818$ for one of the two populations. This lower example concerns a terminal readout, with no assertion about earlier samples. For fixed $k$ and density cap $H=40$, the two bounds give linear order in $e$ for the worst-case absolute error of estimating the fraction from the measured terminal score distribution as $e\downarrow0$. This order comparison follows algebraically from the parameterized bounds. For the upper bound take $h=e/4$ and $d=(e+h)/(k+0.0018)$. The constants are not claimed optimal.

## Why more summaries may still leave the fraction unresolved

At the fixed $T$ constructed above, let each observation be the expectation of one scalar function of switch time. The function can depend on the predicted individual trajectory, and can be selected using preceding exact answers. The only required regularity for both classes of examples below is continuity in switch time on $[l,T]$ for every fixed history of answers.

**Finite information theorem.** For any deterministic rule asking $n$ such questions, and every $\varepsilon>0$, there exist two populations giving exactly the same ordered answers with in-band fractions differing by more than $1-\varepsilon$. The [joint theorem](PopulationNotebook.lean) gives this separately for

* mixtures of at most $n+2$ points per law, with positive real weights, and
* mixtures of at most $n+2$ uniform intervals of positive length per law, with zero mass at every individual point.

All component supports are strictly inside the change window and avoid the classification boundary. They may approach it arbitrarily closely. The common record can depend on the rule and on $\varepsilon$. The two classes need not share the same answers. No uniform bound on the height of the interval densities is imposed. The point-mass version even allows probes continuous only at $\theta$. These claims concern a fixed finite depth and exact expectations. They imply no such gap for every observed record, specific equal-weight sample size, bounded density class or known margin.

A useful special case is any finite list of times in $[0,100]$, including times after $T$. Each probe can use its own fixed response ratio, shared by all members of both candidate populations. The [full-horizon comparison](Population/Horizon.lean) proves continuity in switch time by bounding the change of state while the two capacities differ, then applying Grönwall's inequality. The theorem covers expectations of continuous functions of the sampled states, including any prescribed finite collection of mixed products. The [explicit moment statement](Population/Family.lean) gives identical means, variances and second products. Equality of variances follows from equality of raw moments. A direct individual threshold count has a jump at $\theta$ and falls outside the regularity hypothesis.

### How to match an adaptive sequence

The [construction](Population/Correction.lean) puts mass $B$ very close to one at a movable point $t$. It puts the remaining mass on fixed locations $u_i$ away from the boundary. Their weights $w_i(t)$ are continuous at $\theta$ and positive there. Write

$$
E_t(f)=B f(t)+\sum_i w_i(t) f(u_i).
$$

For every already answered question this expression is constant as $t$ varies on either side of the boundary, with the same value on both sides. The auxiliary weights can be signed away from $\theta$. Only near the end of the argument are actual probability laws selected.

Start with one fixed location. For a new probe $f$ write $A(t)=E_t(f)$. If $A$ is constant away from $\theta$, keep the existing representation. Otherwise choose a new location $u$ on one of the two open sides with $A(u)\ne A(v)$, where $v$ is an existing fixed location. Change the formula by adding

$$
\left(\alpha+\frac{A(\theta)-A(t)}{A(u)-A(v)}\right)(E_u-E_v)
$$

as a linear functional on probes. This preserves total mass and every earlier answer. On $f$ it gives the constant $A(\theta)+\alpha(A(u)-A(v))$. Only one new fixed location is needed. A sufficiently small $\alpha>0$ preserves positivity at $\theta$, hence nearby. The [induction](Population/Adaptive.lean) then follows the branch selected by that answer.

At the end choose $t$ close to $\theta$ on each side. The two fractions differ by at least $2B-1$, which can exceed $1-\varepsilon$. For the [interval construction](Population/Intervals.lean), replace a point $t$ by a uniform law between $t$ and $(\theta+t)/2$. Each averaged probe remains continuous at $\theta$ when extended there by its value at $\theta$. This transformation leaves each component entirely on the same side of the threshold. Matching after the transformation is exact.

### Why the number of questions matters

With exact individual calibration at $\beta\ge1$, ask for the two population averages of $r_h(z)$ and $r_h(z+h)$ at widths $h=1,1/2,1/4,\ldots$. Stop when the two answers agree. They bound the fraction from below and above, so agreement gives the exact answer. For each of the [two types of constructed populations](Population/Stopping.lean) the answers eventually agree. Every component lies strictly to one side of the boundary, and there are only finitely many components. Their distance from the edge need not be known in advance. The number of questions can depend on the population. There is no uniform finite bound across these examples. No termination guarantee is made for measurement error, mass on the boundary or general continuous laws.

## Which additional assumptions make identification possible?

In this section the signal response is fixed, common and at least as bright when occupied. All laws have finite support. The following are exact identification results. They give no guarantee of stable inversion with measurement error.

| Information about change times | Sufficient exact readings |
|---|---|
| A known set of $K$ possible times in the window | The population mean at each candidate time after the first |
| Unknown finite set of times | The whole population mean history on the window |
| At most $K\ge1$ unknown locations per law | Terminal raw reporter moments through degree $2K-1$ |

For the [known set](Population/Grid.lean), the mean at the second candidate isolates the earliest group. All later groups still share the unloaded trajectory, and strict signal ordering separates the first one. Each subsequent reading separates the next group. Normalization supplies the last mass. The proof interpolates any statistic by such readings and a constant. If two laws of unknown finite support have identical mean histories, the histories agree on the union of their supports. The known-grid argument then applies. This reasoning does not cover general continuous laws.

For the [moment count](Population/Powers.lean), the terminal reporter is injective on the allowed change times. Repeated locations can be coalesced by adding their weights. The Lean statement counts support slots in each representation. There are at most $2K$ possible readings across two candidate laws, so polynomials through degree $2K-1$ interpolate arbitrary values on their union. This is the classical finite-support identifiability argument.

**Omitting the last moment can leave almost the entire fraction undetermined.** For each fixed $K$, [two laws](Population/Missing.lean) with at most $K$ locations each can match all terminal raw moments through degree $2K-2$ while their fractions differ by more than $1-\varepsilon$, for any $\varepsilon>0$. All their changes are strictly interior and away from the boundary. At $K=2$, this includes exact equality of mean and variance.

To see the mechanism, center and reverse the reporter using the signed score above. Place the main mass at a tiny positive score $x$. Choose $K-1$ distinct positive radii $r_i$ within the attainable range and interpolate at the squared nodes $r_i^2$ with Lagrange basis functions $L_i$. Take signed coefficients

$$
a_i=-x L_i(x^2)/r_i.
$$

Before normalization, use unit mass at $x$ and mass $|a_i|$ at the radius with the sign of $a_i$. For $0\le j<K-1$, the moment of degree $2j+1$ vanishes because

$$
x^{2j+1}+\sum_i a_i r_i^{2j+1}=0 .
$$

These extra masses tend to zero. Normalize and reflect all the scores about zero. Even moments are unchanged and the required odd moments vanish. The same raw reporter moments therefore agree. The [reflection proof](Population/Reflection.lean) puts the dominant masses on opposite sides, and the actual trajectory comparison realizes each chosen score. For $K=1$ the only matched moment on the lower side is total mass.

## Relation to prior work and scope

[Tay et al.](https://pubmed.ncbi.nlm.nih.gov/20581820/) distinguish single-cell activation fraction from other features of NF-κB response. [Fröhlich et al.](https://journals.plos.org/ploscompbiol/article/file?id=10.1371%2Fjournal.pcbi.1005030&type=printable#page=8) treat snapshot and population-average data separately. [Zechner et al.](https://pubmed.ncbi.nlm.nih.gov/22566653/) show how low-order moments can support predictions of bimodality when fitting a specified stochastic model. Here the law of change times can vary freely within the indicated class.

Bounds on event probabilities given moments have a long history. See [Kemperman, §§3–4](https://digicoll.lib.berkeley.edu/record/113222/files/math_s6_v2_article-11.pdf#page=13) and [Bertsimas and Popescu, §2](https://web.mit.edu/~dbertsim/www/papers/ioana/Optimal-inequalities-in-probability-theory-A-convex-optimization-approach-SIAM15.pdf#page=5). [Wu and Yang, Lemma 4 and Remark 1](https://arxiv.org/pdf/1807.07237#page=14) state the finite-support moment count and its limitation. A related [preprint by Megow, Stein and Verschae, Proposition 10](https://arxiv.org/pdf/2611.04559#page=12) constructs separated peaks with matching polynomial moments on a finite grid. The question here is how much a **tracking fraction** can differ on actual solutions of one switched model, including adaptive queries, and when calibrated population comparisons yield a useful bound. No claim of priority is made.

The feedback motif is motivated by [Filo et al.](https://doi.org/10.1016/j.cels.2025.101512), for which an [erratum is indexed](https://pubmed.ncbi.nlm.nih.gov/41928516/). The binding change, observation law, heterogeneity, thresholds and tolerances here are mathematical assumptions. No experimental trace is fitted or interpreted, and no conclusion depends on the correction's content. The fraction refers to one decision time. It does not measure sustained recovery.
