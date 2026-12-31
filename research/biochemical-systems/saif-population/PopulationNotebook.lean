import Population.Calibration
import Population.Feasibility
import Population.FreeBounds
import Population.Grid
import Population.Horizon
import Population.Intervals
import Population.Missing
import Population.ReferenceEdge
import Population.Reporter
import Population.Rounding
import Population.Stopping

/-! # One in eight or seven in eight?

A reporter gives the same mean and standard deviation in two
populations of eight. At the same instant, just one member of the
first population has enough free output. Seven members of the
second do. The only difference between members is when binding
sites became available.

## Which quantity is in range?

The feedback loop senses free output $y$. We ask for the fraction
with $1.8\le y(T)\le 2.2$ at a common observation time $T$.
The hypothetical reporter reads $S=y+1.5b$, where $b$ is bound
output. The threshold $S_*=S_c(T)$ is the signal at $T$ for
the switch time $c$ giving $y_c(T)=1.8$. The threshold and
the observation time will stay symbolic.

Write $w=S-S_*$ for the individual offset in the figure and
$d=0.0025$ in signal units. Here are all sixteen offsets.

* A has seven at $+d$ and one at $-7d$.
* B has one at $+7d$ and seven at $-d$.

The offsets in each row sum to zero. Squaring removes the sign,
so the population variance of either signal is
$$
\frac{7d^2+(7d)^2}{8}=7d^2=0.00004375.
$$
This uses equal weights and divisor eight. It describes variation
across individual readings. Variation across replicate bulk means
would need its own sampling model.
-/

namespace Population
open Set

theorem offset_moments (d : ℝ) :
    (7*d + (-7*d))/8 = 0 ∧ (7*d + 7*(-d))/8 = 0 ∧
    (7*d^2 + (-7*d)^2)/8 = 7*d^2 ∧ ((7*d)^2 + 7*(-d)^2)/8 = 7*d^2 := by
  constructor
  · ring
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## Can one feedback model produce these readings?

In this dimensionless model of sensor-based antithetic integral
feedback, all five states start at zero. At time $\tau$ the
capacity $L$ rises from zero to two and stays there. The state
is continuous across the switch. With precursor $x$, controller
pools $z_1,z_2$, net binding $v=y(L-b)-b$ and
$u=3.16129\,\kappa/(\kappa+z_2)$ for $\kappa=0.147261$,
the equations in `SAIF.Model` are
$$
\begin{aligned}
x'&=u-x, & y'&=x-y-v, & b'&=v-b/5,\\
z_1'&=2-8z_1z_2-0.03z_1, &
z_2'&=y-8z_1z_2-0.03z_2 .
\end{aligned}
$$
`path a` is the solution for switch time `a`. Its five coordinates
are $x,y,z_1,z_2,b$ in that order. The physical solution is unique
through time 100 among solutions with positive supply denominator.
-/

theorem switched_model (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 100) :
    SAIF.ResourceBounds a (path a) := by
  exact path_valid ha

/-! ## A common observation time

There exists a window $[l,T]$ of width $0.05$ for the switch time.
At the fixed observation time $T$, later switches give strictly more
free output and a strictly lower signal. The free level crosses 1.8
at a unique switch time $c$ inside the window and never exceeds 2.2.
Here `c` is a time. The reporter threshold is $S_* = S_c(T)$.

`Crossing` packages the endpoint inequalities and the crossing.
Existence follows from the equations. No numerical value of $T$,
$c$ or $S_*$ is assumed. The construction needs one such window.
-/

theorem decision_window :
    ∃ l c T : ℝ, Crossing l c T ∧ StrictMonoOn (free T) (Icc l T) ∧
      (∀ a ∈ Icc l T, free T a ≤ 11/5) ∧
      StrictMonoOn (score (1/2) c T) (Icc l T) := by
  obtain ⟨l,c,T,w⟩ := crossing_exists
  exact ⟨l,c,T,w,w.strict,fun _ ha => w.cap ha,w.score_order (by norm_num)⟩

/-! ## The sign of a reading

`report β T a` is $y(T)+\beta b(T)$ for switch time $a$.
The proofs use $k=\beta-1$ and the signed score
$z=S_*-S=-w$. In this window a nonnegative score means in range.
Equivalently, a positive plotted offset means too little free output.
Equality at the threshold counts as in range.
-/

theorem classify {l c T a : ℝ} (w : Crossing l c T) (ha : a ∈ Icc l T) :
    tracking T a = if report (3/2) T a ≤ report (3/2) T c then 1 else 0 := by
  rw [w.score_label (k := 1/2) (by norm_num) ha]
  simp only [score, sub_nonneg, show (1 : ℝ) + 1/2 = 3/2 by norm_num]

/-! Both ends of the window clear the free threshold by at least
0.035. `Window.compare` bounds the signal difference for two
switch times from below by $D^2/14+kD$, where $D$ is the increase
in free level. Continuity then gives every plotted offset from
$-7d$ to $7d$, including the four used above.
-/

theorem attainable_offset {l c T : ℝ} (w : Crossing l c T)
    (u : ℝ) (hu : |u| ≤ 7/400) :
    ∃ a ∈ Icc l T, report (3/2) T a - report (3/2) T c = u := by
  obtain ⟨a,ha,eq⟩ := w.score_span (k := 1/2) (x := -u) (by norm_num)
    (by rw [abs_neg]; exact hu.trans (by norm_num [cost]))
  refine ⟨a,ha,?_⟩
  unfold score at eq
  rw [show (1 : ℝ) + 1/2 = 3/2 by norm_num] at eq
  linarith only [eq]

/-! ## The two populations

A `Mix` assigns positive weights summing to one to a finite list
of switch times. `Empirical 8` assigns weight $1/8$ to each of
eight members. Several members can switch at the same time.

`Crossing.exact_reporter` builds each row from two switch times
with multiplicities seven and one. It verifies the mean, variance
and fraction on the same trajectories. The proof below exhibits
the two populations at one common $T$. The reporter moments agree
exactly, including their absolute mean $S_*$.
-/

theorem one_or_seven :
    ∃ l c T : ℝ, Crossing l c T ∧ ∃ p q : Mix,
      Empirical 8 p ∧ Empirical 8 q ∧
      p.Supported (Icc l T) ∧ q.Supported (Icc l T) ∧
      ReporterData (1/2) c T (1/400) p ∧ ReporterData (1/2) c T (1/400) q ∧
      p.mean (report (3/2) T) = report (3/2) T c ∧
      p.mean (report (3/2) T) = q.mean (report (3/2) T) ∧
      p.variance (report (3/2) T) = 7*(1/400)^2 ∧
      p.variance (report (3/2) T) = q.variance (report (3/2) T) ∧
      p.mean (tracking T) = 1/8 ∧ q.mean (tracking T) = 7/8 := by
  obtain ⟨l,c,T,w⟩ := crossing_exists
  obtain ⟨_,⟨p,hp,sp,dp,fp⟩,q,hq,sq,dq,fq⟩ :=
    w.exact_reporter (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) < 1/400) (by norm_num [cost])
  refine ⟨l,c,T,w,p,q,hp,hq,sp,sq,dp,dq,?_,?_,?_,?_,fp,fq⟩
  all_goals rw [show (3 : ℝ)/2 = 1 + 1/2 by norm_num]
  · exact dp.avg
  · exact dp.avg.trans dq.avg.symm
  · exact dp.var
  · exact dp.var.trans dq.var.symm

/-! ## How sharp is the comparison?

For eight equal weights, zero mean offset and nonzero variance
force at least one member on either side. The two rows therefore
attain the smallest and largest possible counts.

There is also a bound for arbitrary positive weights under extra
information. `ReporterData` includes the two moments and
$d\le |z|\le7d$ for each member. If $I$ is the band indicator,
$$
8dI-7d\le z\le8dI-d .
$$
Averaging and using the zero mean score gives the same extremes.
The signal clearance also keeps the free levels away from 1.8.
-/

theorem reporter_extremes {l c T : ℝ} (w : Crossing l c T)
    {p : Mix} (hp : p.Supported (Icc l T)) (data : ReporterData (1/2) c T (1/400) p) :
    p.mean (tracking T) ∈ Icc (1/8 : ℝ) (7/8) ∧
    ∀ i, 1/350 ≤ |free T (p.time i) - 9/5| := by
  refine ⟨w.reporter_bounds (by norm_num) (by norm_num) hp data,?_⟩
  intro i
  linarith only [w.clearance (by norm_num) hp data i]

/-! ## A measurement that separates the two rows

At $T$ assign one calibrated score to each possible switch time.
Members with the same switch time share that measured value. Allow
absolute error up to 0.0005, including threshold error. Here
$|z|\ge0.0025$. Clip the measured score divided by 0.002 to
$[0,1]$ **before averaging**. Each score is then exactly zero or
one, so its average recovers the fraction. The two bulk moments
alone cannot supply this average.
-/

theorem noisy_scores {l c T : ℝ} (w : Crossing l c T) {p : Mix}
    (hp : p.Supported (Icc l T))
    (gap : ∀ i, 1/400 ≤ |score (1/2) c T (p.time i)|)
    (z : Probe) (err : ∀ i, |z (p.time i) - score (1/2) c T (p.time i)| ≤ 1/2000) :
    p.mean (fun a => ramp (1/500) (z a)) = p.mean (tracking T) := by
  exact w.ramp_signal (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hp
    (fun i => by linarith only [gap i]) z err

/-! ## Direct free measurements

What if the two moments come from free levels themselves?
Eight at 1.795 and two at 1.825 give two in range. One at 1.765
and nine at 1.805 give nine in range. Both means are 1.801 and
both population standard deviations are 0.012. `FreeData` also
excludes free levels strictly between 1.795 and 1.805. With that
extra gap the two fractions are sharp for these moments.
-/

theorem direct_free {l c T : ℝ} (w : Crossing l c T) :
    (∀ p : Mix, p.Supported (Icc l T) → FreeData T p →
      p.mean (tracking T) ∈ Icc (1/5 : ℝ) (9/10)) ∧
    (∃ p : Mix, Empirical 10 p ∧ p.Supported (Icc l T) ∧ FreeData T p ∧
      p.mean (tracking T) = 1/5) ∧
    (∃ p : Mix, Empirical 10 p ∧ p.Supported (Icc l T) ∧ FreeData T p ∧
      p.mean (tracking T) = 9/10) := by
  exact w.exact_free_interval

/-! ## When one mean is enough

Compare a measured population mean $M$ with a measured unloaded
reference $F$ at the same time. For this test, all switches occur
in the last 0.1 units, including the observation time. The common
occupied-to-free response ratio is $1+k\ge1.5$. The reference
has the same start, rates and calibration. Each reading has
absolute error at most 0.0002.

Suppose $1.83\le F\le2.19$. Each failure contributes at least
0.0149 above the true reference. No other member reduces the excess.
If $M-F\le0.001$, the true mean excess is at most 0.0014.
At least 90% of the population weight is in range. With equal
weights this gives a headcount fraction. A difference below
$-0.0004$ would contradict the assumptions. `mean_test_attained`
gives a population meeting the test.
-/

theorem reference_test {l T k F M : ℝ} (w : Window l T) {p : Mix}
    (hp : p.Supported (Icc l T)) (contrast : 1/2 ≤ k)
    (er : |F - base T| ≤ 1/5000) (em : |M - p.mean (report (1+k) T)| ≤ 1/5000)
    (range : F ∈ Icc (183/100 : ℝ) (219/100)) (gap : M - F ≤ 1/1000) :
    -(1/2500) ≤ M - F ∧ 9/10 ≤ p.mean (tracking T) := by
  exact ⟨consistent w hp (by linarith only [contrast]) er em,
    mean_test w hp contrast er em range gap⟩

/-! ## Can more averages settle every case?

Now allow arbitrary positive weights summing to one, with no fixed
number of members or common clearance. A `Survey n` asks for $n$
exact scalar averages. A deterministic rule can choose each next
quantity from earlier answers. For any given past answers, that
quantity must be continuous in the switch time. The direct band
indicator has a jump and falls outside this class.

Fix the rule and any $\varepsilon>0$. Two populations can give
identical answers while their fractions differ by more than
$1-\varepsilon$. The pair and record can depend on the rule and
the tolerance. This is a worst case over records.

The first construction uses at most $n+2$ points per population.
The second uses mixtures of uniform intervals without point masses.
Each interval joins a switch time to its midpoint with the crossing,
staying on that same side. The two constructions need not give
the same answers as each other.
-/

theorem population_limit :
    ∃ l c T : ℝ, Crossing l c T ∧
      ∀ n : ℕ, ∀ a : Survey n, a.Admissible (Icc l T) → ∀ ε : ℝ, 0 < ε →
        (∃ p q : Mix, OnSides l c T n p q ∧
          a.answers p.mean = a.answers q.mean ∧
          1-ε < q.mean (tracking T) - p.mean (tracking T)) ∧
        (∃ p q : Mix, OnSides l c T n p q ∧
          Atomless (spread c p) ∧ Atomless (spread c q) ∧
          a.answers (spread c p) = a.answers (spread c q) ∧
          1-ε < spread c q (tracking T) - spread c p (tracking T)) := by
  obtain ⟨l,c,T,w⟩ := crossing_exists
  refine ⟨l,c,T,w,?_⟩
  intro n a h ε ep
  have regular : a.Regular c := by
    induction n with
    | zero => trivial
    | succ n ih =>
      obtain ⟨f,next,rfl⟩ := a.unpack
      rw [Survey.admissible_ask] at h
      rw [Survey.regular_ask]
      exact ⟨(h.1).continuousAt (Icc_mem_nhds w.left w.right), fun x => ih (next x) (h.2 x)⟩
  exact ⟨w.ambiguity a regular ep, continuous_populations w a h ep⟩

/-! ## A stopping rule without a fixed budget

When exact individual scores are available, average two continuous
ramps that bracket the band indicator. Halve their widths until the
averages agree. `Settles` proves the bracketing and eventual agreement
for each law built above. Each has a gap from the crossing, but
there is no common lower bound on its size.
-/

theorem stopping_rule {l c T k : ℝ} (w : Crossing l c T) (kn : 0 ≤ k)
    {p : Mix} (hp : p.Supported (sides l c T)) :
    Settles c T k p.mean ∧ Settles c T k (spread c p) := by
  exact stop_both w kn hp

/-! ## A known bound on the number of switch times

If each law has at most $K=n+1$ locations, terminal reporter
moments through degree $2K-1$ suffice. The reporter is injective
on the window when the occupied-to-free response ratio is $1+k$
with $k\ge0$. Polynomial interpolation on the union of the two
supports therefore determines every average. With just one fewer
moment the fraction gap can still be arbitrarily close to one.

All results concern one mathematical model and fractions at a
single time. The rates, signals, error bounds and switch times
have no experimental calibration. No observation here establishes
sustained recovery.
-/

theorem moment_threshold {l c T k : ℝ} (w : Crossing l c T) (kn : 0 ≤ k) (n : ℕ) :
    (∀ p q : Mix, p.Supported (Icc l T) → q.Supported (Icc l T) →
      p.size ≤ n+1 → q.size ≤ n+1 → Powers p q (report (1+k) T) (2*n+1) →
      ∀ f : Probe, p.mean f = q.mean f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ p q : Mix,
      p.Supported (sides l c T) ∧ q.Supported (sides l c T) ∧
      p.size = n+1 ∧ q.size = n+1 ∧ Powers p q (report (1+k) T) (2*n) ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T)) := by
  exact ⟨fun _ _ hp hq sp sq m => bounded_support w kn hp hq sp sq m,
    fun _ e => missing_moment w kn n e⟩

end Population
