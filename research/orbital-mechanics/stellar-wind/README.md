# Can reversing two bursts let a planet escape?

The [annotated notebook](StellarWindNotebook.lean) collects eight checked
claims. The [Research Note](https://gimlelabs.com/research-notes/stellar-wind/)
includes an interactive illustration. All proofs are independent of the
numerical illustration.

## Half a period

Set the initial gravitational parameter, orbital radius and specific
angular momentum equal to one. The initial period is $2\pi$. Let
$q(t)$ be the fraction of initial mass lost by time $t$. Given a time
$0\le T\le\pi$, rate $F>0$ and total $0\le Q<1$, assume $Q\le FT$,
$q(0)=0$, $q(T)=Q$ and $0\le q(t)-q(s)\le F(t-s)$ for
$0\le s\le t\le T$. With $p=\dot r$ the equations are

$$
\dot\theta=1/r^2,\qquad \dot r=p,\qquad
\dot p=1/r^3-(1-q)/r^2.
$$

Initially $r=1$ and $p=\theta=0$. There is no recoil, delay or other force.
[HalfOrbit.compress](HalfOrbit.lean) gives exactly one cumulative profile
of at most two full-rate bursts with the same final radius, signed radial
velocity and swept angle. Zero-length and touching bursts can give multiple
descriptions of the same function. The measurements alone need not identify
the original wind.

The code uses $d$ for the initial wait, $a$ for the first burst's loss
and $b$ for the amount of rate capacity unused during the gap. After
waiting, the successive durations are $a/F$, $b/F$ and $(Q-a)/F$.
The remaining time is spent coasting.

### Proof map

1. [Global flow](LongWind/Unique.lean) gives existence and uniqueness on
   any finite interval. [Stability](HalfOrbit/Continuity.lean) controls all
   three observations uniformly in the input.
2. [Exact secants](HalfOrbit/Secant.lean) give a scalar equation for
   the difference of two radii. A [storage estimate](HalfOrbit/Budget.lean)
   bounds the integral of each positive excess $\max(q-3(r-1),0)$ by
   $1/\sqrt{3}$. The proof freezes the loss in a one-sided comparison,
   so derivatives of a general wind are unnecessary.
3. [Phase](HalfOrbit/Spacing.lean) bounds the distance between consecutive
   zeros of the homogeneous response. Its [weighted integral](HalfOrbit/Green.lean)
   stays positive even if the response changes sign. This supports
   [comparison functions](HalfOrbit/Sign.lean) with prescribed signs.
4. [The pairing](HalfOrbit/Compare.lean) proves [three comparison rules](HalfOrbit/Orders.lean).
   At equal swept angle, one crossing of the cumulative loss histories
   orders radius. At equal angle and radius two crossings order velocity.
   [Selection](HalfOrbit/Select.lean) uses intermediate values on compact
   level sets to match all three coordinates and prove uniqueness.

## Reverse two bursts

For $T=\pi$, $F=1$ and $Q=3/5$, put the first burst at the beginning
and the second at the end. Use fractions of the initial mass throughout.
The proof treats the exact solutions on the full observation interval.

* [15% first, 45% last](Reversal/Short.lean) gives negative final energy.
* [45% first, 15% last](Reversal/Long.lean) gives positive final energy.

[Continuation](Reversal/Future.lean) constructs trajectories for all
future times with no further loss. [Conservation and growth](Reversal/Coast.lean)
show that the radius stays bounded in the first case and tends to
infinity in the second.

## Replay

Install Elan and Git. From the directory containing this README run

~~~sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
~~~

The expected audit is 547 theorems across 75 modules.
The project pins Lean and Mathlib v4.36.0. The first run fetches their
dependencies. [Checks](Checks.lean) imports the public statements and
regressions. [Audit](Audit.lean) checks every imported project module,
rejects new axioms and permits only propext, Classical.choice and
Quot.sound as theorem dependencies. The saved Glitnir record applies
to the exact annotated notebook and its checked sources.
