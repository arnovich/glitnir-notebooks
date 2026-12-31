# The same freshwater, in a different order

Two symmetric pulses spend the same amount of time at each of the same
two levels. Both stay above a static tipping threshold from start to finish.
One leads to reversed flow. The other recovers.

Open [SaltNotebook.lean](SaltNotebook.lean) for the annotated proof.
The calculation concerns a **nondimensional scalar box model** with fixed
temperatures and equal volumes. It supplies no forecast or calibrated
threshold for the Atlantic.

## The experiment

Let \(Y\) denote the salinity contrast and \(1-Y\) the signed transport.
In the original time \(s\) the equation is

\[
  \frac{dY}{ds}=F-Y|1-Y|.
\]

Take the baseline forcing \(F=15/64\) and start at \(Y=3/8\).
When forcing returns to baseline, \(Y=5/8\) separates two basins.
On the dividing line itself the state stays at \(5/8\).

Use \(t=s/8\), \(x=8Y-4\), and \(q=64F-16\).
Write \(r=2\arctan(1/2)\). The low level is \(65/256\), the high level
\(17/64\). Both exceed \(1/4\). Times in the table are in \(t\) units.

| Pulse | Successive levels and durations | Salinity at release | Limit after release |
| --- | --- | --- | --- |
| High in the middle | low \(r\), high \(r\), low \(r\) | \(21/26\) | \(1/2+\sqrt{31}/8\) |
| High at the edges | high \(r/2\), low \(2r\), high \(r/2\) | \(147/248\) | \(3/8\) |

Both flows are still forward at release. The first salinity then rises above
one, reversing transport. Every integral of a function of the level agrees
between the pulses. That includes the total forcing and all its moments.
The two histories are also symmetric around the same midpoint.

## What duration and total exposure determine

Choose \(0<b<k\). During an excursion allow **every** interval-integrable
\(q(t)\) with \(b^2\le q(t)\le k^2\) throughout the time window.
Represent its duration and integral by equivalent nonnegative times \(W,R\),

\[
 T=W+R,\qquad \int_0^T q(t)\,dt=Wb^2+Rk^2 .
\]

When only the two extreme levels occur, \(W\) is the low time and \(R\)
the high time. Define \(L_v(z)=\arctan(z/v)/v\). For
\(0\le W\le 2L_b(1)\), choose \(c,e\in[0,1]\) by

\[
  W=2(L_b(1)-L_b(c))=2L_b(e).
\]

The two thresholds give exact answers.

* **Some** admissible history reverses if and only if \(R>2L_k(c)\).
* **Every** admissible history reverses if and only if
  \(R>2(L_k(1)-L_k(e))\).

The interval between these numbers has positive width whenever
\(0<W<2L_b(1)\). At every point strictly inside, the two orders in the table
generalize to histories with opposite limits. Exactly on a threshold,
the corresponding extremal history reaches the dividing state. Beyond
\(W=2L_b(1)\) every history reverses for any \(R\ge0\).

## The argument

Before reversal the state obeys \(x'=x^2+q\). To reach \(x=1\) from
\(x=-1\), consider the exposure weighted by \(z^2+q(t)\) for a fixed
\(z\in[0,1]\). Its cost per unit increase in state is

\[
 \frac{z^2+q}{x^2+q}.
\]

The derivative of this fraction with respect to the level has the sign
of \(x^2-z^2\). The minimum cost therefore uses high forcing inside
\([-z,z]\) and low forcing on either side. The maximum uses the opposite
order. Integrating the two bounds and matching the prescribed times
gives the sharp tests. Constant-level legs attain the bounds.

The proof also checks the part after the threshold. In scaled variables
the full rate is \(16+q-(4+x)|4-x|\). The quadratic continuation used for
the clock comparison is bounded outside \([-4,4]\), avoiding a pole.
A separate comparison proves that the decision at \(x=1\) agrees with
the absolute-value equation for every input. Both stages of that equation
exist and are unique. Exponential estimates at the restored forcing
give the two asymptotic outcomes.

## Replay

The project uses Lean 4.36.0 and pins Mathlib and its package dependencies.
Run these commands at the project root.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[SaltChecks.lean](SaltChecks.lean) checks both single-level critical
durations, the zero horizon, the original forcing levels and the direction
of the example. [Audit.lean](Audit.lean) inspects the transitive axiom
dependencies of all project theorems. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed.

## Guide to the proof

| Question | Lean sources |
| --- | --- |
| How can arbitrary integrable inputs be solved? | [Evolution](SaltPulse/Evolution.lean), [Model](SaltPulse/Model.lean) |
| How are exact legs and equal histograms checked? | [Clock](SaltPulse/Clock.lean), [Pulses](SaltPulse/Pulses.lean), [Example](SaltPulse/Example.lean) |
| Where do the sharp bounds and positive gap come from? | [Bounds](SaltPulse/Bounds.lean), [Sharp](SaltPulse/Sharp.lean), [Gap](SaltPulse/Gap.lean) |
| Does the full equation give the same crossing decision? | [Barrier](SaltPulse/Barrier.lean), [Ocean](SaltPulse/Ocean.lean), [Passage](SaltPulse/Passage.lean) |
| Why does a pulse determine an eventual outcome? | [Release](SaltPulse/Release.lean), [Limit](SaltPulse/Limit.lean), [Outcome](SaltPulse/Outcome.lean), [Phenomenon](SaltPulse/Phenomenon.lean) |

## Background and limits

[Stommel (1961)](https://doi.org/10.1111/j.2153-3490.1961.tb00079.x)
introduced the mechanism of two stable flow regimes. The fixed-temperature
reduction here follows the salt budgets in
[these Harvard course notes, equation 2](https://courses.seas.harvard.edu/climate/eli/Courses/misc/Eilat/Sources/Thermohaline-circulation/02-THC/3-Stommel-model/notes-Stomel-model.pdf).
The numerical normalization and pulse pair are choices for this calculation.

[Enache et al., section II](https://arxiv.org/abs/2401.07712)
derive the rectangular overshoot time for the fold equation.
[Soons et al. (2025)](https://doi.org/10.1088/2632-072X/ae06e7)
study forcing rates and added freshwater volume in a more detailed box model
with additional feedbacks. Direct comparison of threshold values across
those models would require physical calibration and model justification.

The contribution presented here is a checked two-sided classification in
the stated scalar model and an exact equal-histogram example. Mathematical
priority remains open. On the forward branch, substituting \(x=-u'/u\)
turns the crossing problem into \(u''+qu=0\) with endpoint slope
conditions. This connects the calculation to classical rearrangement
questions for vibrating strings. See the [introductory discussion of
Krein's extremal problem](https://www.math.u-szeged.hu/ejqtde/p2318.pdf).
The substitution is background, outside the formal proof.
