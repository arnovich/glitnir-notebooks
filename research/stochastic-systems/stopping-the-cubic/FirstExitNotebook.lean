import Crossing.CubicNoiseSafety
import Crossing.ScaleProbability
import Crossing.ScaleValue
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.OrnsteinUhlenbeck

/-! # How likely is a noisy system to reach four?

An Euler simulation starts at one and reads zero two ticks later.
Could it have crossed four in between? We will see a run where the
missing reading is five. The harder question is how to bound the risk
of a crossing by the continuous solution at **any time**, even between
consecutive ticks. The simulation can reach zero. The solution stays positive.

Consider the Itô equation driven by standard Brownian motion $B$.
$$
dX_t=-(X_t+X_t^3)\,dt+X_t\,dB_t.
$$
Start at $X_0=1$. The cubic pulls large values toward zero. The same
Brownian increment has twice the effect at two as it has at one.

We construct a solution and find the exact probability that it ever
reaches four. The answer is about one in 27 million. A short argument
with squares gives a first bound of $1/16$ along the way. Both arguments
keep the first reading outside the interval.

## One step of the numerical model

For a step length $h$ and increment $d$, freeze both coefficients
at the old state $y$. This is the ordinary Euler update.
-/

namespace FirstExit.Notebook

open Filter MeasureTheory ProbabilityTheory GimleLean.Probability
open GimleLean.Probability.Stepped
open scoped NNReal

theorem tick (h : ℝ≥0) (y d : ℝ) :
    driftEuler (fun x => x ^ 3) h y d = y * (1 + d - h * (1 + y ^ 2)) := by
  unfold driftEuler
  ring

/-! ## The missing reading

Take $h=1/200$. The first input is $4.01$ and the second is $-0.87$.
$$
1(1+4.01-0.01)=5,\qquad 5(1-0.87-0.13)=0.
$$
These are deterministic test inputs. We will not assign a probability
to this particular pair.

For comparison we also run a second update, the split step described
below. When either magnitude reaches four, keep both values and ignore
later inputs. The Euler coordinate of this stopped pair still reads five
after the second tick. The original Euler run is free to return to zero.
-/

theorem crossing_trace :
    let h : ℝ≥0 := 1 / 200
    let d := fun i : ℕ => if i = 0 then (401 : ℝ) / 100 else -87 / 100
    let e := driftEuler (fun x => x ^ 3) h
    let pair := stoppedPair 4 (splitStep (fun x => x ^ 3) h) e
    run e 1 d 1 = 5 ∧ run e 1 d 2 = 0 ∧ (run pair (1, 1) d 2).2 = 5 := by
  intro h d e pair
  refine ⟨?_, ?_, ?_⟩
  · norm_num [ProbabilityTheory.IteratedRandomMap.run, e, driftEuler, d, h]
  · norm_num [ProbabilityTheory.IteratedRandomMap.run, e, driftEuler, d, h]
  · let p := run pair (1, 1) d 1
    have hp : p.2 = 5 := by
      unfold p pair
      rw [run_succ, run_zero]
      unfold stoppedPair
      rw [stopped_of_not_le (V := fun q : ℝ × ℝ => ENNReal.ofReal (max |q.1| |q.2|))
        (x := (1, 1)) (h := not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff
          (by norm_num : (0 : ℝ) < 4)).mpr (by norm_num)))]
      norm_num [e, driftEuler, d, h]
    have hs : pair p (d 1) = p := by
      unfold pair stoppedPair
      apply stopped_of_le
      apply ENNReal.ofReal_le_ofReal
      exact (show (4 : ℝ) ≤ |p.2| by rw [hp]; norm_num).trans (le_max_right _ _)
    change (pair p (d 1)).2 = 5
    rw [hs, hp]

/-! ## A first bound for all the readings

Take independent Gaussian inputs with mean zero and variance $h$.
Choose an inner radius $0<r\le4$. Before reaching it, put
$a=h(1+y^2)$. When $h\le1/49$, we have $h\le a\le1$. Therefore
$$
\mathbb E[(Y')^2\mid y]
\qquad =y^2((1-a)^2+h)\le y^2.
$$
The square starts at one. Stopped on first reaching magnitude $r$,
it has expectation at most one and is at least $r^2$ on a breach.
This bounds the probability of a breach in any finite prefix by $1/r^2$.
The numerical state can change sign.
-/

theorem prefix_safety {h : ℝ≥0} (hh : (h : ℝ) ≤ 1 / 49)
    {r : ℝ} (hr : 0 < r) (hrb : r ≤ 4) (n : ℕ) :
    pathMeasure (gaussianReal 0 h) {d | ∃ k ≤ n,
      r ≤ |run (driftEuler (fun x => x ^ 3) h) 1 d k|} ≤ ENNReal.ofReal (1 / r ^ 2) := by
  have he := drift_euler_breach (h := h) (cubic_slopes 4) (by norm_num)
    (by fun_prop) (by linarith) hr hrb n
  simpa only [not_lt] using he.2.2

/-! ## Compare two readings only until exit

The cubic has unbounded slope on the real line. Inside $(-4,4)$ its
secant $x^2+xy+y^2$ lies between zero and 48, and $|x^3|\le64$.
These are the only coefficient bounds we need for the comparison.

The split step first applies the cubic drift, then solves the linear
stochastic part exactly. Use the same input $d$ as Euler.
$$
S'=(s-hs^3)e^{d-3h/2}.
$$
At a common start $x$ put $A=e^{d-3h/2}$. The one-step difference
is $x(A-1+h-d)+hx^3(1-A)$. Its two terms share the noise.
Bounding the square of their sum by twice the sum of their squares
lets us use Gaussian moments without assuming independence.

At two possibly different starts $s,y$ in the interval, for $h\le1/147$,
the resulting estimate is
$$
\mathbb E[(S'-Y')^2]
\qquad \le (1+3h)(s-y)^2+32896h^2.
$$
Here $147=3(1+48)$ and $32896=8(4^2+64^2)$.
-/

theorem local_moment {h : ℝ≥0} (hh : (h : ℝ) ≤ 1 / 147) :
    LocalComparison (gaussianReal 0 h) (splitStep (fun x => x ^ 3) h)
      (driftEuler (fun x => x ^ 3) h) 4 3 32896 h := by
  have he := split_euler_moment (h := h) (cubic_slopes 4) cubic_bound
    (by exact_mod_cast (show (h : ℝ) ≤ 1 by linarith)) (by linarith)
  norm_num at he
  exact he

/-! ## Why freeze both readings?

After exit the gap stays constant, so the estimate extends to the
entire stopped pair. In particular it includes any overshoot.
Start both processes at one. Use $n>0$ steps with $h=T/n\le1/147$.
The probability that the absolute stopped gap ever reaches $\delta>0$
by tick $n$ is at most
$$
\frac{32896\,T^2 e^{3T}}{n\delta^2}.
$$
This bound can exceed one for a coarse grid. Its use is that it tends
to zero for fixed $T$ and $\delta$. It compares two discrete processes.
We still have to connect the grid to the continuous path.
-/

theorem stopped_error (T : ℝ≥0) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hh : (T : ℝ) / n ≤ 1 / 147) :
    let h := T / (n : ℝ≥0)
    BreachWithin (stoppedPair 4 (splitStep (fun x => x ^ 3) h)
      (driftEuler (fun x => x ^ 3) h)) (1, 1) (gaussianReal 0 h) n
      (fun p => |p.1 - p.2| < δ)
      (32896 * (T : ℝ) ^ 2 * Real.exp (3 * T) / δ ^ 2 / n) := by
  intro h
  refine stopped_pair_error (T := (T : ℝ)) (L := 3) (C := 32896) ?_ ?_ (by norm_num)
    (by norm_num) T.coe_nonneg (by norm_num) 1 hδ hn ?_
  · unfold splitStep dampedFactor geometricFactor
    fun_prop
  · unfold driftEuler
    fun_prop
  · simpa only [h, NNReal.coe_div, NNReal.coe_natCast] using
      local_moment (h := h) (by simpa only [h, NNReal.coe_div, NNReal.coe_natCast] using hh)

/-! ## A continuous solution

The linear part has multiplier $G_t=e^{B_t-3t/2}$. Write $X=GZ$ where
$$
Z_t=\frac{1}{\sqrt{1+2\int_0^t G_s^2\,ds}}.
$$
Both factors are positive. Since $Z'=-G^2Z^3$, the term $G\,dZ$
gives exactly the drift $-X^3\,dt$. The product identity gives the
Itô integral equation almost surely at each fixed time.

We use a Brownian motion with continuous sample paths, adapted to
a filtration from which its future increments are independent.
The solution also has finite expected square integrals of both
coefficients on bounded time intervals.
-/

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}
    (hB : IsBrownianReal B P) (ha : Adapted F B)
    (hi : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω)
      inferInstance) (F s) P) (hc : ∀ ω, Continuous (fun t => B t ω)) :
    IsDriftDiffusionSolution P F B (fun x => -x - x ^ 3) id 1 (cubicNoise B) :=
  cubic_noise_solution hB ha hi hc

/-! ## Could the path touch four between ticks?

Dividing the split recurrence by $G$ gives the ordinary Euler method
for $Z$. On a bounded time interval its error at the grid marks
vanishes uniformly along almost every path as the mesh shrinks.

Take $0<r<4$ and $\delta=(4-r)/4$. Suppose Euler stays inside $r$
and the stopped gap stays below $\delta$. At any first exit the
reference would still have magnitude below $r+\delta<4$, a
contradiction. The same gap estimate therefore holds for the free pair.

Allow another $\delta$ for the reference error. That leaves all grid
values of $X$ below $r+2\delta<4$ in magnitude. A continuous path
that touches four must exceed this smaller threshold at nearby marks
on every sufficiently fine grid. Let the mesh shrink, then let $r$
increase to four. The bound is $1/16$ for every horizon.
-/

theorem continuous_safety {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) :
    P {ω | ∃ t ≤ T, 4 ≤ |cubicNoise B t ω|} ≤ ENNReal.ofReal (1 / (4 : ℝ) ^ 2) :=
  cubic_noise_safety hB T (by norm_num)

/-! ## What does the square miss?

The square never increases on average. Near four it falls steeply, so
the bound $1/16$ gives away almost everything. We want a function whose
average stays constant until exit. For this equation it is
$$
S(x)=\int_0^x u^2e^{u^2}\,du.
$$
Itô's formula gives $S(X)$ the drift $\tfrac12x^2S''(x)-(x+x^3)S'(x)$.
This is zero for every $x$, as the derivative of $S'$ shows.
-/

theorem balance (x : ℝ) :
    HasDerivAt cubicScale (x ^ 2 * Real.exp (x ^ 2)) x ∧
      ∃ s, HasDerivAt (fun x => x ^ 2 * Real.exp (x ^ 2)) s x ∧
        x ^ 2 / 2 * s - (x + x ^ 3) * (x ^ 2 * Real.exp (x ^ 2)) = 0 := by
  refine ⟨cubicScale_hasDerivAt x, (2 * x + 2 * x ^ 3) * Real.exp (x ^ 2), ?_, by ring⟩
  have h := (hasDerivAt_pow 2 x).fun_mul ((hasDerivAt_pow 2 x).exp)
  refine h.congr_deriv ?_
  norm_num
  ring

/-! ## The exact chance of ever reaching a level

Start at one and take $b>1$. Suppose we stop on reaching $b$. The average
of $S$ is still $S(1)$. A path that has reached $b$ contributes $S(b)$.
After a long time every other path is close to zero and contributes almost
nothing. Only one probability is consistent with this balance.
$$
\mathbb P(X\text{ ever reaches }b)=\frac{S(1)}{S(b)}.
$$
The proof runs this argument on the split step $S'$ from above. Its
logarithm moves by a Gaussian amount plus a small drift, so one step
changes the average of $S$ by at most a constant times $h^{3/2}$. We stop
the values of $S$ from growing just beyond $b$, which controls the
overshoot. The total error over $T/h$ steps vanishes with $h$. The split
path converges to the solution on almost every path, and both the upper
and the lower bound survive the limit.
-/

theorem exact_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {b : ℝ} (hb : 1 < b) :
    P {ω | ∃ t, b ≤ cubicNoise B t ω} = ENNReal.ofReal (cubicScale 1 / cubicScale b) :=
  (cubic_hit_probability hB hb).2

/-! ## How small is it at four?

No numerical integration is needed. Comparing derivatives gives
$S(1)\le e/2-153/210$ and $S(4)\ge\tfrac{15}{8}e^{16}$, with similar
bounds on the other side. The ratio lies between one in 29 million and
one in 26 million. Numerically it is about one in 27.4 million.
-/

theorem chance_of_four :
    1 / 29000000 < cubicScale 1 / cubicScale 4 ∧
      cubicScale 1 / cubicScale 4 < 1 / 26000000 :=
  cubicScale_ratio_four

/-! ## One event over the whole future

Crossing events grow with the horizon, so their union has the limiting
probability. Positivity comes from the explicit formula. We now construct
the driver as well, giving one solution whose chance of staying strictly
between zero and four forever is exactly $1-S(1)/S(4)$. That is more than
$1-1/26{,}000{,}000$. We make no claim that the solution is unique.

The first bound needs less. It uses only the size of the coefficients in
the interval, and its grid estimate applies to any measurable scalar
updates satisfying the local bound. The exact value needs the function
$S$, which a new equation would have to supply.
-/

theorem realized_safety :
    ∃ (μ : Measure (ℝ≥0 → ℝ)) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (B X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ), IsBrownianReal B μ ∧ Adapted F B ∧
      (∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
        (F s) μ) ∧ IsDriftDiffusionSolution μ F B (fun y => -y - y ^ 3) id 1 X ∧
      (∀ᵐ ω ∂μ, X 0 ω = 1 ∧ Continuous (fun t => X t ω)) ∧
      μ {ω | ∀ t, 0 < X t ω ∧ X t ω < 4} =
        ENNReal.ofReal (1 - cubicScale 1 / cubicScale 4) ∧
      ENNReal.ofReal (1 - 1 / 26000000) < μ {ω | ∀ t, 0 < X t ω ∧ X t ω < 4} := by
  obtain ⟨μ, h⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hm, hc, _, hB⟩ :=
    h.exists_isBrownianReal_modification (fun t => measurable_pi_apply t)
  have ha := adapted_natural_of_measurable hm
  have hi := hB.toIsPreBrownianReal.indep_natural hm
  have hs := solution hB ha hi hc
  have hp := cubic_stay_probability hB (b := 4) (by norm_num)
  refine ⟨μ, _, B, _, hB, ha, hi, hs, ?_, hp, ?_⟩
  · filter_upwards [hB.eval_zero_ae_eq_zero, cubicNoise_continuous hB] with ω hw hcont
    exact ⟨by simp [cubicNoise, dampedPath, dampedFactor, geometricFactor, hw], hcont⟩
  · have hr := chance_of_four.2
    rw [hp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

end FirstExit.Notebook
