# A stronger middle coupling can lower the best transfer

Consider two stable states connected through two lossy states. The
experimenter can redesign both outer pulses and choose any finite duration.
Fix a separate upper bound on the integral of each squared pulse amplitude.
A tenfold increase in the middle coupling can then **reduce the best
possible output by more than one ninth**.

The [checked research notebook](UnequalNotebook.lean) covers the comparison,
the conditions under which an upper bound is exact, and the explicit
strong-coupling limit. See [related work](RelatedWork.md) for the distinction
between a steady transmission peak and finite-energy pulse transfer.

## Experiment

Use the real resonant chain of [Yuan, Koch, Salamon and Tannor, Eq. 13](https://arxiv.org/pdf/1004.4050).
The two middle amplitudes decay at the same positive rate g.

```text
x' = −pa         a' = px − ga − Kb
y' =  sb         b' = Ka − gb − sy
```

The initial amplitudes are (1,0,0,0), ordered as (x,a,b,y). The middle
coupling K is constant. The pump p and readout s are continuous real
functions of time, with either sign allowed. Define their respective
fluence caps P and S by ∫p² ≤ P and ∫s² ≤ S. We study V(K), the supremum
of the final population y² over all such experiments of finite duration.
All numbers below use the coefficients in these equations.

### A finite example

Set g = 1, P = 1/5 and S = 269/50. At K = 5/2 even the larger cap is
below 2√(g² + K²) = √29.

| Middle coupling | Checked inequality | Proof |
| --- | --- | --- |
| 0 ≤ K ≤ 1 | V(K) ≤ 1/20 | One-pulse estimate |
| K = 5/2 | V(K) > 0.0602 | Logistic pulse, finite preparation and reversal |
| K = 25 | V(K) ≤ 4/75 | Quadratic comparison on the reachable range |
| K ≥ 25 | V(K) ≤ 0.05346 | Rescaled comparison |

The last comparison gives V(K) < (8/9)V(5/2) for every K ≥ 25.
The strong-coupling limit below is 1/21 in this example, so
V(K) < (4/5)V(5/2) once K is large enough.
A global maximizing coupling exists in (1,25). Its exact value and the
best attainable population there remain open. The
[example](Contrast/Example.lean) proves the relative loss uniformly over
both tails of K. These inequalities compare independently optimized pulse
pairs.

## Where the upper bound is exact

For positive g, P and S, define

```text
U = (P + 2g)(S + 2g)
R = 4K² / U
C = PS / U
```

The simple bound V(K) ≤ C holds for every K. When both caps are strictly
below 2√(g² + K²), a tighter bound at R ≤ 1 is C · 4R/(1+R)².

* For R ≤ 1, K > 0 and strictly subcritical positive caps, this tighter
  bound is exact **if and only if P = S**. The proof of a strict gap
  uses a cubic observable, including an additional estimate at R = 1.
* For **any** unequal positive caps, the set of K ≥ 0 with V(K) = C is
  compact and satisfies the strict necessary condition
  1 < R < 1 + (P+S)²/[3(S−P)²].
* At g = 1, P = 1.999972 and S = 1.999976, the entire closed interval
  1.999999 ≤ K ≤ 2.000001 meets C. The proof constructs limiting
  pulses using two simultaneous endpoint conditions. This interval
  is a sufficient range.

The checked strip and the necessary band leave a gap. We do not know
a general formula for V(K) at finite unequal caps. The separate Lean
project CrossingNotebook shows the set meeting C is empty if the
larger budget is at least seventeen times the smaller one. Whether
every nonempty set of such couplings is connected remains unresolved here.

## Strong-coupling limit

Take p₀ = min(P,S) and z = min(max(P,S),p₀+4g). Then

```text
V(K) → 4p₀z / (p₀ + z + 4g)²         as K → +∞.
```

The proof gives an O(1/K) error bound, with constants allowed to depend
on g, P and S. The limiting value is strictly below C for every fixed
unequal pair. For example, when g = 1, P = 2 and S = 6, the limit is
1/3 and the simple ceiling is 3/8.

## Proof map

| Question | Lean declaration | Source |
| --- | --- | --- |
| Can a stronger link hurt? | `Chain.beyond` | [Comparison](Contrast/Example.lean) |
| Where is the maximum in the example? | `Chain.interior_optimum` | [Optimization](Contrast/Example.lean) |
| Is the tighter peak sharp? | `Chain.high_iff` | [Rigidity](Rigidity/High.lean) |
| Can an unequal pair reach the ceiling? | `Chain.optimal_strip`, `Chain.exact_interval` | [Shooting](Coupling/Interval.lean) |
| How can one exclude a coupling? | `Chain.off_band` | [First moment](Band/Window.lean) |
| How close are the two optima after changing K? | `Chain.coupling_lipschitz` | [Sensitivity](Coupling/Sensitivity.lean) |
| Which value survives strong coupling? | `Chain.fast_rate`, `Chain.fast_limit` | [Limit](Fast/Limit.lean) |

## Checking the proofs

This standalone package targets Lean and Mathlib v4.36.0. With the normal
Mathlib toolchain and cache available, run the following in this directory.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The build includes the notebook and the regression cases in
[Checks.lean](Checks.lean). [Audit.lean](Audit.lean) inspects the theorem
declarations in every project module. It rejects added axioms or any
dependence beyond `propext`, `Classical.choice` and `Quot.sound`.
