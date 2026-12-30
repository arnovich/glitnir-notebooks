import OneBit
import OneBitLimits

/-! # How late can one noisy reading still help?

An enzyme is produced at a rate in $[0,14.4]$. There are two possible
demands. Either demand stays zero or at time $\tau\in[1,2]$ it jumps to
$\alpha\in[0.9405,1.01]$ for the rest of the run. The job is to keep
the metabolite in $[0.8,1.2]$ continuously from a deadline $H$ to time 25.

We use the four equations and full parameter family in `MissingBit.Model`.
The substrate $S$, biomass $X$, enzyme $E$ and metabolite $M$ satisfy
$$
\begin{aligned}
S'&=-gX, & X'&=(g-d)X,\\
E'&=v-(d_E+g)E, &
M'&=aE-(b+g)M-\frac{\ell M}{1+kM}.
\end{aligned}
$$
Here $g=rS(1-\theta E^n/(K^n+E^n))$, $v$ is production and $\ell$ is
demand. The removal coefficient $k$ ranges from 0 to 0.05. The proof
uses integral equations on the original domain, with $E\ge0$ and
$1+kM\ne0$. All rate comparisons are integrated over time.

The previous result, `MissingBit.incompatible`, rules out every shared
time schedule even for the shorter window $[4,7]$. How much observation
is needed to do better?
-/

namespace OneBit.Notebook
open MissingBit Set

/-! ## A single comparison

Choose a start time $s$, a reading time $T$ and a threshold $c$ before
seeing any data. Production is zero until $s$, then 14.4 until $T$.
At $T$ receive just the answer to $M(T)+e<c$, where $|e|\le\delta$.

* On a low reading, continue at 14.4.
* Otherwise, including a tie, stop until $H$, then produce at 9.

Both schedules are fixed beforehand. By `branch_prefix`, their
trajectories for the same demand agree up to and including $T$.
The observation therefore has a value independent of the choice it
triggers. The following theorem includes every error, even one
large enough to give a wrong answer.
-/

/-- The actual observation and the resulting trajectory are well defined. -/
theorem one_reading (p : Plant) {x₀ : State} (h0 : Initial x₀)
    {d : ℝ → ℝ} (hd : Demand d) (s T H c e : ℝ) (ht : T ∈ horizon) :
    ∃ (reply : Bool) (x : ℝ → State), PolicyRun p x₀ d s T H c e reply x ∧
      ∀ r y, PolicyRun p x₀ d s T H c e r y → reply = r ∧ EqOn x y horizon :=
  policy_well_posed h0 hd ht

/-! ## Time for the enzyme to act

The substrate never increases, so $g\le0.051(0.901)\le0.046$.
Under maximum production the two lower comparisons are
$$
E'\ge14.4-8.126E, \qquad M'\ge0.99 E-2.066 M.
$$
Starting the lower comparison at zero gives a bound on $M$ above
0.8 after 1.53 time units. Once demand has been present for a full
unit of time the upper bound is at most 1.2. This gives the loaded
continuation in `loaded_band`.

Without the step, the enzyme keeps supplying metabolite for a while
after production stops. The estimates in `OneBit.Envelopes` track
$M+0.14 E$ from below and $M+0.14575 E$ from above. The pause must
be long enough to avoid overshoot and short enough to prevent
undershoot. The inequalities in `Timing` give both guarantees.
-/

/-! ## Fixed thresholds

`Success` means that for both histories and every allowed error there
is a unique reply and trajectory, the reply correctly identifies
the history, and the band holds throughout $[H,25]$.
`Settings.guarantee` proves this from explicit rational inequalities
for a whole interval of possible reading times. Each run takes just
one reading at the time selected in advance.
-/

/-- With 0.24 time units left before the deadline, error 0.14 is allowed. -/
theorem late_reading (p : Plant) {x₀ : State} (h0 : Initial x₀)
    {α τ : ℝ} (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    Success p x₀ α τ 2.47 3.76 4 1.037 0.14 :=
  latest_four.guarantee (by norm_num) p h0 ha hτ

/-- With production from time zero and a new threshold, an earlier reading
tolerates more than twice that error. -/
theorem larger_error (p : Plant) {x₀ : State} (h0 : Initial x₀)
    {α τ : ℝ} (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    Success p x₀ α τ 0 3.42 4 1.337 0.285 :=
  centered p h0 ha hτ

/-- One reading also suffices for tracking from time 3. -/
theorem earlier_deadline (p : Plant) {x₀ : State} (h0 : Initial x₀)
    {α τ : ℝ} (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    Success p x₀ α τ 1.47 2.724 3 1.072 0.115 :=
  latest_three.guarantee (by norm_num) p h0 ha hτ

/-! ## What if the plant and initial state are known exactly?

Predict the no-demand reading $M_0(T)$ under maximum production.
Set $c=M_0(T)-\delta$. A tie is now possible on the no-demand history
and is classified correctly. A loaded reading is strictly below $c$
whenever the true gap $D=M_0-M_1$ exceeds $2\delta$.

With a common input before $T$, the supply cancels. The gap stays
nonnegative, and after time 2 it satisfies
$$ D'\ge0.86 M_0-1.916 D. $$
Substituting the lower envelope for $M_0$ gives the explicit estimate
`gapMin`. The two thresholds below may depend on the exact plant and
starting state. They can be fixed before the amplitude, possible
arrival time, actual occurrence or error is known. Each claim uses
one observation. For this formula, upward rounding of the exact threshold
can misclassify the tie. A separate choice in `margin_four` and
`margin_three` sets the nominal threshold 0.00025 lower, allowing that
much absolute threshold error in addition to the stated reading error.
-/

/-- Two separate calibrated policies, one for each tracking deadline. -/
theorem calibrated_choices (p : Plant) {x₀ : State} (h0 : Initial x₀) :
    (∃ c : ℝ, ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
      Success p x₀ α τ 0 3.43 4 c 0.336) ∧
    (∃ c : ℝ, ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
      Success p x₀ α τ 0 2.45 3 c 0.20) :=
  ⟨calibrated_later p h0, calibrated_three p h0⟩

/-! ## Exactly when is a single comparison enough?

Take $H\le4$ and $\delta\ge0$. Fix the plant, initial state, possible
step, reading time and two schedules sharing their prefix. Write $U$ and $V$ for the possible
readings without error, respectively without and with the step.
The equations imply $U\ge V$. We need each history to have some
successful continuation. What else can prevent a robust decision?

If $U-V\le 2\delta$, errors can move both readings to their midpoint.
The controller would then use the same schedule for both histories.
This contradicts `MissingBit.incompatible` on $[4,7]$. Conversely,
strictly disjoint error intervals make the midpoint a valid threshold.
This proves an exact criterion for a given schedule pair, even allowing
arbitrary binary decisions and a relabelling of the schedules.

Suppose each schedule works on its labelled history. With ties sent
to rest, the threshold interval is $V+\delta<c\le U-\delta$ by `strict_cutoff_iff`.
Sending a tie to the loaded branch gives $V+\delta\le c<U-\delta$
by `Trial.cutoff_iff`. Both conventions permit the midpoint as a threshold
when the gap exceeds twice the error. A tie there is then impossible.
-/

open OneBitLimits

theorem one_bit_iff {p : Plant} {x₀ : State} {α τ T δ H : ℝ} (P : Trial p x₀ α τ T)
    (hh : H ≤ 4) (hδ : 0 ≤ δ) :
    (∃ f, P.Robust δ f H 25) ↔
      (∀ b, ∃ i, Band (P.x b i) H 25) ∧ 2 * δ < P.reading false - P.reading true :=
  decision_iff P hh hδ

/-! ## How late? How noisy?

`Uniform T δ H` asks for a common time and radius over the full family.
It allows each known plant, initial state, potential amplitude and
arrival time its own pair of measurable schedules and decision function.
`Success.feasible` shows that our single reading works in this class.

Two members of the family constrain every such guarantee. Under large
linear removal, waiting too long leaves an impossible tradeoff. Enzyme
already present at the decision keeps supplying metabolite even after
production stops. Too little enzyme prevents the loaded history from
catching up even at maximum production. Under a small, late step with
saturating removal, the reading gap is bounded from above both by its
growth so far and by how much can be recovered in the remaining time.
See `limits` and `limits_early` for the resulting time-dependent bounds.

The first two conjuncts of each theorem give two different plans.
The next gives necessary bounds for every common time. The final
one bounds the radius even when the time is chosen separately for
each set of known data. These inequalities leave room between the
constructions and the limits. They do not determine global optima.
-/

/-- Achievable pairs and strict necessary conditions for tracking from time 4. -/
theorem tracking_from_four :
    Uniform 3.76 0.14 4 ∧ Uniform 3.43 0.336 4 ∧
    (∀ T δ : ℝ, 0 ≤ δ → Uniform T δ 4 →
      2 < T ∧ T < 3.90 ∧ (T ≤ 3.43 → δ < 0.3535)) ∧
    (∀ δ : ℝ, 0 ≤ δ → AdaptiveTime δ 4 → δ < 0.366) := by
  refine ⟨latest_four.uniform (by norm_num), uniform_calibrated.1, ?_, ?_⟩
  · intro T δ hd h
    obtain ⟨a, b, _⟩ := limits hd h
    exact ⟨a, by linarith, fun ht => by linarith [radius_by_343 hd h (by linarith)]⟩
  · intro δ hd h
    linarith [radius hd h]

/-- Achievable pairs and strict necessary conditions for tracking from time 3. -/
theorem tracking_from_three :
    Uniform 2.724 0.115 3 ∧ Uniform 2.45 0.20 3 ∧
    (∀ T δ : ℝ, 0 ≤ δ → Uniform T δ 3 →
      2 < T ∧ T < 2.935 ∧ (T ≤ 2.45 → δ < 0.2119)) ∧
    (∀ δ : ℝ, 0 ≤ δ → AdaptiveTime δ 3 → δ < 0.2895) := by
  refine ⟨latest_three.uniform (by norm_num), uniform_calibrated.2, ?_, ?_⟩
  · intro T δ hd h
    obtain ⟨a, b, _⟩ := limits_early hd h
    exact ⟨a, by linarith, fun ht => by linarith [radius_by_245 hd h (by linarith)]⟩
  · intro δ hd h
    linarith [radius_early hd h]

end OneBit.Notebook
