# One orbit is the exact limit for two bursts

[Research Note](https://gimlelabs.com/research-notes/full-orbit/) ·
[Annotated Lean notebook](FullOrbitNotebook.lean) ·
[Checked reader](https://notebooks.gimlelabs.com/orbital-mechanics/FullOrbitNotebook.html)

For a circular initial orbit under isotropic mass loss, two full-rate
intervals suffice to match every wind **if and only if the deadline is
at most one initial period**. The guarantee quantifies over all rate
caps, total losses and histories. Later, some histories still have matches.

## What is matched

Normalize the initial radius, gravitational parameter and specific angular
momentum to one. The initial period is $2\pi$. The planet is a test particle.
The change of the central force is instantaneous, with no recoil, drag,
tides or other bodies. Write $q$ for cumulative fractional loss, $p$ for
signed radial velocity and $\theta$ for unwrapped angle. The
[equations](OrbitLoss/Newton.lean) in elapsed time are

$$
\dot r=p,\quad \dot p=r^{-3}-(1-q)r^{-2},\quad \dot\theta=r^{-2},
\qquad r(0)=1,\quad p(0)=\theta(0)=q(0)=0.
$$

Fix $T\ge0$, $F>0$ and $0\le Q<1$, with $Q\le FT$. An allowed wind
ends at $q(T)=Q$ and satisfies $0\le q(t)-q(s)\le F(t-s)$ on
$0\le s\le t\le T$. For a [pair](Wind/Delay.lean) wait $d$, run
at rate $F$ for $a/F$, coast for $b/F$, run for $(Q-a)/F$, then coast
to $T$. Every pair of ordered intervals has this description. Given
$[u,v]$ and $[w,z]$, take $d=u$, $a=F(v-u)$ and $b=F(w-v)$.

* [FullOrbit.compress](FullOrbit.lean) gives exactly one such cumulative
  function matching $Q,r(T),p(T),\theta(T)$ for $0\le T\le 2\pi$.
  Empty or touching intervals can admit several descriptions.
  [FullOrbit.intervals_iff and FullOrbit.unique_pair](FullOrbit/Intervals.lean)
  prove the equivalence and the uniqueness result for arbitrary ordered
  intervals on the observation window.
* [FullOrbit.sharp](FullOrbit.lean) classifies deadlines even if we only ask
  for existence. [Universal](FullOrbit/Limit.lean) specifies the quantifiers.
* [LongWind.obstruction](LongWind/Horizon.lean) produces a positive gap
  for every pair even when the final angle is left free. The companion
  theorem `paired` supplies solutions for the competitors.

## Inside the positive proof

1. [Change clocks](FullOrbit/Path.lean). In the swept angle variable
   $x=1/r$ satisfies $x'=-p$, $p'=x-1+q$ and $t'=1/x^2$. If the loss
   is positive the final angle is strictly less than the elapsed time.
2. [Compare two orbits](FullOrbit/Pair.lean) at equal angle. A linear
   equation for a test function makes the derivative of a boundary
   expression equal to a positive weight times the test and the
   difference of the physical rates. [Interpolation](FullOrbit/Interpolate.lean)
   and [signs](FullOrbit/Signs.lean) align the test with the switches.
3. [Separation](FullOrbit/Separation.lean) is the key hypothesis behind
   interpolation. [Integral estimates](FullOrbit/VolterraSeparation.lean)
   use the available time on each prefix. [Taylor bounds](FullOrbit/Taylor.lean)
   reduce the last trigonometric estimates to polynomial inequalities.
   [Rectangles](FullOrbit/Rectangles.lean) and [slabs](FullOrbit/Slabs.lean)
   verify the two families by kernel computation. [Partition](FullOrbit/Partition.lean)
   proves the coverage rule. [Pack](FullOrbit/Pack.lean) proves the sign
   check on the encoded integer coefficients.
4. [Boundary](FullOrbit/Boundary.lean) and [prefix](FullOrbit/Prefix.lean)
   comparisons give local control of the endpoint map.
   [Continuation](FullOrbit/Global.lean) mixes a known pair at $T/2$
   with the requested wind while increasing the deadline to $T$.
   [Compactness](FullOrbit/GlobalCompact.lean) includes the endpoint.
   [Uniqueness](FullOrbit/Criterion.lean) holds on the observation interval.

## Counterexamples after one period

Set $Q=2\pi F$. In each row the target runs at $F$ on the listed intervals
and coasts otherwise. Every pair with the same cap and total loss has
$E=|r(T)-R(T)|+|p(T)-P(T)|$ strictly greater than the indicated margin.
For the first row write $h=(T-2\pi)/4$.

| Deadline | Positive cap up to | Active intervals | Margin |
| --- | --- | --- | --- |
| 2π < T ≤ 4π | h³/20000 | [0,h], [3h,2π+h], [2π+3h,T] | Fh³/10 |
| 4π < T < 4π+π/6 | 1/(10000T) | [0,π/2], [3π/2,5π/2], [7π/2,4π] | F/4 |
| T ≥ 4π+π/6 | 1/(10000T) | [0,π/3], [3π/2,5π/2], [7π/2,4π+π/6] | F/4 |

The proof compares cosine integrals over the active times, allowing
[an explicit error](LongWind/Drift.lean) for the actual orbital clock.
See the [near](LongWind/Near.lean) and [far](LongWind/Far.lean) arguments.
The rate bounds are sufficient. We make no optimality claim about them.

## Reproduce the checks

This standalone project pins Lean and Mathlib v4.36.0. With Elan and Git
installed, run these commands from this directory. The kernel checks on
the polynomial certificates may take several minutes.

~~~sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
~~~

[Checks](Checks.lean) tests the endpoint, failure at every positive offset,
the worked example with $h=1$ and the coefficient checker. [Audit](Audit.lean)
inspects every project theorem, including private helpers. It rejects new
axioms and dependencies outside propext, Classical.choice and Quot.sound.
The expected count is 1,857 theorems across 145 modules. The saved Glitnir
record covers the eight declarations in the annotated notebook.
