import LipidPanel
import LipidTiming

/-! # Do different lipid trajectories mean different turnover?

Two pools each keep half of their starting composition. One picks up most
of its new material early, the other late. If their common source changes
over time, their final compositions can differ.

We test this possibility for two lipid classes, phosphatidylethanolamine
(PE) and phosphatidylglycerol (PG). In the first palmitate series, assume
up to 5% relative error in each signal. Equal retention fails if the
incoming blend averaged over each interval must match between classes.
Equal retention works with a shared changing source. The distinction
matters even when timing and source variation are both limited.

## Start with one interval

Rescale the interval to $[0,1]$. Each class has a composition $x$,
a continuous nonnegative rate $\rho$ and the same continuous source
composition $z$ as the other class. Each coordinate obeys
$$
x'(t)=\rho(t)(z(t)-x(t)),\qquad r=\exp\left(-\int_0^1 \rho(t)\,dt\right).
$$
Here $r$ is the weight of the old composition in the final one.
We equate that weight across PE and PG within each interval.
The rate profiles may differ. The weight per unit time of incoming
material that remains at the end is
$$
f(t)=\rho(t)\exp\left(-\int_t^1 \rho(s)\,ds\right).
$$
Its integral is $1-r$. A time with a large $f$ contributes more
to the final blend. Lean calls the pair of histories a `Gap`.
-/

namespace LipidTurnover
open LipidTiming

/-- Each final coordinate is the retained part plus the weighted input. -/
theorem endpoint {ι : Type} [Fintype ι] {r : ℝ} {x y : Row ι}
    (g : Gap r x y) (i : ι) :
    y.pe i = r * x.pe i + (∫ t in (0 : ℝ)..1, g.pe.f t * g.z t i) ∧
    y.pg i = r * x.pg i + (∫ t in (0 : ℝ)..1, g.pg.f t * g.z t i) := by
  rw [g.first.incoming i (g.continuous i), g.second.incoming i (g.continuous i)]
  constructor <;> ring

/-! ## An example with equal replacement

A single marker starts at 50% in both classes. Its share in the source
rises linearly from 20% to 80%. PE weights early times more heavily
and ends at 47.5%. PG weights late times more heavily and ends at 52.5%.
The rest of the composition is unobserved. These are illustrative
fractions, separate from the measured signals below.
-/

/-- Positive continuous rates achieve the two different endpoints. -/
theorem half_retained :
    ∃ g : Gap 0.5 (⟨fun _ : Unit => 0.5, fun _ => 0.5⟩ : Row Unit)
      ⟨fun _ => 0.475, fun _ => 0.525⟩,
      (g.Active ∧ g.Skew 3 ∧ g.Range 4) ∧
      (∀ t, g.z t () = 0.2 + 0.6*t) ∧
      (∀ t, g.pe.f t = 0.5 * (1.5 - t)) ∧ (∀ t, g.pg.f t = 0.5 * (0.5 + t)) := by
  exact two_endpoints

/-! ## What is measured?

[Van den Berg et al., FEBS Letters (2025), Figure 3B](https://doi.org/10.1002/1873-3468.15092)
report grouped relative LC–MS counts. We use the signals before grouping
from [Gregory Bokinsky and Stefan van den Berg, Figshare v1](https://doi.org/10.6084/m9.figshare.27302661.v1),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
We selected ten matched diacyl labels and the positive-time rows, then
removed a common scale from each class in each sample. Reading the
spreadsheet is a separate check documented in the project README.

Our model treats the labels as disjoint composition coordinates.
Unmeasured channels carry the remaining mass. A positive response
factor for each class and label stays fixed within a fit. Each class
has its own free scale at each time. The predicted signal may differ
from each recorded value by at most a fraction $\varepsilon$ of that
value. These simultaneous allowances are sensitivity tests. The data
do not establish the size of the errors.

The free scales absorb the lower edge of the error interval. We can
therefore use a multiplicative window from 1 to `factor ε`, where
$$
k(\varepsilon)=\frac{1+\varepsilon}{1-\varepsilon}.
$$
-/

/-- Both ways of specifying relative error allow exactly the same observations. -/
theorem signal_window {ι : Type} {a b : ι → ℝ} {m x : Row ι}
    {ε : ℝ} (h : ε < 1) :
    Within ε a b m x ↔ Seen ((1+ε)/(1-ε)) a b m x := by
  exact within_iff h

/-! ## Two explanations of the same palmitate series

Series A has samples at minutes 1, 2, 5, 10, 15 and 20.
That is 120 signals over five gaps. The first sampled composition
is free. Each new gap starts where the previous gap ended. Its source
and rates may change at the boundary.

First require the incoming blend averaged with each class's own
weights to agree between classes in each gap. This discrete model
even permits a complete reset. With equal retained fractions the
signals cannot fit at 5% error. With separate retained fractions
a fit exists already at 3.54%. The two models can refit the gains.
-/

/-- The interval model and the continuous model read the same 120 signals. -/
theorem same_series (t : ℕ) (ht : t ≤ 5) :
    (palmA t).pe = (LipidPanel.palmA t).pe ∧
    (palmA t).pg = (LipidPanel.palmA t).pg := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- A shared effective blend can fit when the two retentions are free. -/
theorem separate_retention :
    (¬ ∃ a b, LipidPanel.Fits 5 (LipidPanel.factor 0.05) a b LipidPanel.palmA) ∧
    ∃ a b, LipidPanel.FlexFits 5 (LipidPanel.factor 0.0354) a b LipidPanel.palmA := by
  exact ⟨LipidPanel.first_palmitate.1 _ le_rfl, LipidPanel.first_palmitate.2⟩

/-! Now keep retention equal. Let the two classes sample the same
time-varying source with different timing. Impose two limits throughout
each gap.

* $D$ bounds the PE and PG endpoint weights $f$ by each other in
  both directions. It constrains the timing of arrivals that survive.
* $H$ bounds each measured source coordinate between some level
  $\ell\ge 0$ and $H\ell$. The level can vary by label and gap.
  The hidden remainder has no such limit.

At 5% error both limits can be set to two. Every sequence of
retentions strictly between zero and one works. `History` requires
positive rates throughout the gap. `Common` asks for equal positive
retention and the same effective incoming blend.
-/

/-- Changing only the timing assumption permits the equal-retention explanation. -/
theorem twofold {r : ℕ → ℝ} (hr : Prescribed 5 r) :
    ¬ Common 5 (factor 0.05) palmA ∧
    ∃ a b, History 5 (factor 0.05) 2 2 a b palmA r := by
  exact Palm.at_five_percent hr

/-! ## How tight can the two limits be?

Let $u$ and $v$ be the contributions of a particular incoming label
to the two endpoints, after subtracting the retained parts. Equal
integrals of the weights and a shared source imply
$$
u\le Bv,\qquad v\le Bu,\qquad B=\frac{DH+1}{D+H}.
$$
In particular, setting either limit to one forces equal contributions.
The timing limit applies to $f$, which can differ from the raw rate
$\rho$ by a time-dependent survival factor.
-/

/-- The comparison applies to each incoming coordinate, including zeros. -/
theorem joint_limit {ι : Type} [Fintype ι] {r D H : ℝ} {x y : Row ι}
    (g : Gap r x y) (hd : 1 ≤ D) (hh : 1 ≤ H) (timing : g.Skew D)
    (source : g.Range H) : Comparable ((D*H+1)/(D+H)) r x y := by
  exact g.joint hd hh timing source

/-! ## A strict threshold for palmitate A

Write $C_t$ for the PE ratio of 16:0/16:0 to 14:0/17:1 divided by
the corresponding PG ratio at minute $t$. Taking the ratio again
across times cancels the fixed response factors. For this series
the cutoff is the positive fourth root of $C_2/C_{20}$.

Lean indexes the two times by 1 and 5, and the two labels by 3
and 1. `Palm.ratio` divides PE by PG for one label at one time.
The expression below rearranges the same contrast. The proof of
the threshold uses additional rows. This pair of times alone
does not give a decision rule for other data.
-/

/-- The cutoff comes from the full-precision signal ratios. -/
theorem measured_cutoff :
    Palm.cutoff ^ 4 =
      Palm.ratio 1 3 * Palm.ratio 5 1 / (Palm.ratio 1 1 * Palm.ratio 5 3) ∧
    1.372158 < Palm.cutoff ∧ Palm.cutoff < 1.372159 := by
  exact ⟨Palm.power, Palm.bounds⟩

/-! For errors from zero through 3% the complete test is
$$
k(\varepsilon)\,\frac{DH+1}{D+H}>\sqrt[4]{C_2/C_{20}}.
$$
Equality fails. `Fits` allows nonnegative rates. The forward
implication rules out every choice of fixed gains below the
threshold. The converse constructs a fit across all six samples.
The 5% comparison above uses a separate proof.
-/

/-- For any prescribed retentions the strict inequality is necessary and sufficient. -/
theorem decision {ε D H : ℝ} {r : ℕ → ℝ} (he : 0 ≤ ε) (limit : ε ≤ 0.03)
    (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : Prescribed 5 r) :
    Fits 5 (factor ε) D H palmA r ↔
      Palm.cutoff < (1+ε)/(1-ε) * ((D*H+1)/(D+H)) := by
  exact Palm.sharp he limit hd hh hr

/-- At 1% assumed error a common ceiling of 2.24 fails and 2.25 works. -/
theorem one_percent {r : ℕ → ℝ} (hr : Prescribed 5 r) :
    ¬ Fits 5 (factor 0.01) 2.24 2.24 palmA r ∧
    Fits 5 (factor 0.01) 2.25 2.25 palmA r := by
  rw [decision (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr,
      decision (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr]
  constructor
  · exact not_lt.mpr (le_trans (by norm_num) (Palm.bounds.1).le)
  · exact (Palm.bounds.2).trans_le (by norm_num)

/-! ## Does a faint signal drive the result?

Among the ten matched labels, 14:0/17:1 has the smallest PG signal
in every palmitate A sample. With exact readings the ten-label test
fails at 2.311 and succeeds at 2.312. Dropping that marker changes both
bounds substantially. A smaller panel keeps only the five labels
made from 16:0, 16:1 and 18:1. The omitted labels join the hidden
remainder. We never assume the selected panel exhausts the pool.
-/

/-- These comparisons use zero error and the same retention sequence. -/
theorem sensitivity {r : ℕ → ℝ} (hr : Prescribed 5 r) :
    (¬ Fits 5 1 2.311 2.311 palmA r ∧ Fits 5 1 2.312 2.312 palmA r) ∧
    (¬ Fits 5 1 1.725 1.725 (pullback dropOne palmA) r ∧
      Fits 5 1 1.727 1.727 (pullback dropOne palmA) r) ∧
    (¬ Fits 5 1 1.553 1.553 (pullback five palmA) r ∧
      Fits 5 1 1.555 1.555 (pullback five palmA) r) := by
  exact ⟨Palm.ten hr, Palm.nine hr, Palm.five_panel hr⟩

/-! ## What carries over to the six series?

There are two series each for palmitate, palmitoleate and
cis-vaccenate. Their 38 samples give 760 matched signal values.
Each series separately rules out two 1.5-fold limits at 1% error,
even after dropping 14:0/17:1. `Replication.Mismatch` states
both exclusions for every choice of retention.
-/

/-- The 1.5-fold exclusion holds on both panels in each series. -/
theorem six_exclusions :
    Replication.Mismatch 5 palmA ∧ Replication.Mismatch 5 palmB ∧
    Replication.Mismatch 6 oleA ∧ Replication.Mismatch 4 oleB ∧
    Replication.Mismatch 6 cisA ∧ Replication.Mismatch 6 cisB := by
  exact Replication.six

/-! Conversely, without fixed ceilings all 760 signals fit exactly.
Choose any positive gains shared across the six series and any
retentions strictly between zero and one. Some finite ceiling then
works. The ceiling can be large. The timing and source may differ
by series and interval.

This flexibility applies to any finite table of positive readings.
In `exact_history` the free scales let measured labels occupy a
small part of the pool. Exact agreement here gives little evidence
for a particular biological mechanism.
-/

/-- The same calibration works for every series at a sufficiently large ceiling. -/
theorem six_histories {a b : Fin 10 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {r₁ r₂ r₃ r₄ r₅ r₆ : ℕ → ℝ}
    (h₁ : Prescribed 5 r₁) (h₂ : Prescribed 5 r₂)
    (h₃ : Prescribed 6 r₃) (h₄ : Prescribed 4 r₄)
    (h₅ : Prescribed 6 r₅) (h₆ : Prescribed 6 r₆) :
    ∃ D : ℝ, 1 < D ∧ History 5 1 D D a b palmA r₁ ∧ History 5 1 D D a b palmB r₂ ∧
      History 6 1 D D a b oleA r₃ ∧ History 4 1 D D a b oleB r₄ ∧
      History 6 1 D D a b cisA r₅ ∧ History 6 1 D D a b cisB r₆ := by
  exact all_six ha hb h₁ h₂ h₃ h₄ h₅ h₆

/-! ## What else would constrain retention?

An independent lower bound on coverage can already bound retention.
Suppose the ten labels represent at least 80% of the true PG
composition at minute 1 in palmitate A. With exact signals the
minute-one composition then has weight at most 32.875% at minute 20.
A fraction of recorded counts cannot establish this coverage premise.
The bound does not estimate the survival of individual molecules.

The conclusions concern compatibility with stated assumptions.
Unresolved labels, selective losses, remodeling or changing response
factors could invalidate the model. The comparisons neither identify
a biological mechanism nor estimate an absolute flux.
-/

/-- High initial PG coverage gives a conditional upper bound on cumulative retention. -/
theorem coverage {X : ℕ → Row (Fin 10)} {a b : Fin 10 → ℝ} {r : ℕ → ℝ}
    (measured : ∀ t ≤ 5, Composition (X t) ∧ Seen 1 a b (palmA t) (X t))
    (courses : ∀ t < 5, Nonempty (Gap (r t) (X t) (X (t+1))))
    (cover : 0.8 ≤ ∑ i, (X 0).pg i) :
    r 0 * r 1 * r 2 * r 3 * r 4 ≤ 0.32875 := by
  have pos (t : ℕ) (ht : t < 5) := (courses t ht).some.pe.bounds.1
  have p := mul_pos (mul_pos (mul_pos (mul_pos (pos 0 (by decide)) (pos 1 (by decide)))
    (pos 2 (by decide))) (pos 3 (by decide))) (pos 4 (by decide))
  linarith only [Palm.pg_coverage measured courses, mul_le_mul_of_nonneg_left cover p.le]

end LipidTurnover
