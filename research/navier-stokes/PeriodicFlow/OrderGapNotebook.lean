import PeriodicFlow.OrderGain
import PeriodicFlow.FullPhysical
import PeriodicFlow.ExactEstimator

/-! # How many corrections does a proof need?

Start two certification tests with the same fluid, the same trial
solution and the same error allowance. Let both tests subdivide time
as finely as they like. As the current strengthens, the minimum order
of one test grows exponentially relative to the other.

Here an **order** counts transport corrections. Each test must keep the
same order and approximation on all of its finitely many time intervals.
-/

namespace PeriodicFlow.Notebooks
open Filter Real Topology

/-! ## A shear carries a weaker wave

For $a>0$, start with
$$
 U_a(x,y,z)=(0,a\sin x,a^{-2}\sin y).
$$
The flow is unforced, periodic with period $2\pi$ and has unit viscosity.
Set $S=ae^{-t}\sin x$ and $v_0=a^{-2}e^{-t}\sin y$. Apply the transport
correction repeatedly,
$$
 v_{j+1}(t)=-\int_0^t e^{(t-s)\Delta}S(s)\partial_yv_j(s)\,ds.
$$
Order $r$ uses $V_r=(0,S,\sum_{j=0}^r v_j)$. The equation error comes
from the last transport term $S\partial_yv_r$.

### Why adding first can matter {fold}

Imagine one mode has contributions $+7$ and $-6$. Adding the absolute
values gives $13$, while taking the magnitude after summation gives $1$.
This difference matters because the estimate enters a squared growth
rate inside an exponential. On each interval the bound evolves as
$$
 E_{\mathrm{out}}=
 \left(E_{\mathrm{in}}+\int d(t)\,dt\right)
 \exp\left(\int c(t)\,dt\right).
$$

The coarse test bounds terms separately and simplifies their time
dependence. The full test sums at each frequency first. Writing
$M(v)=\sum_k|\widehat v_k|$ and
$X(v)=\sum_{k\ne0}|\widehat v_k|/|k|$, the full rates are
$c=M(V_r)^2/2$ and $d=X((0,0,S\partial_yv_r))$.

## Establish both minimum orders

For zero starting discrepancy, the two asymptotic scales are
$$
 R_c=\frac{e^{2a}}{48a^5}, \qquad
 R_f=\frac{a^2}{4\log a}.
$$
Take either test with its scale $R$. Fix $0<\varepsilon<1$.
For all sufficiently large $a$, every finite subdivision fails at
orders $r\le(1-\varepsilon)R$. Some subdivision succeeds at order
$\lceil(1+\varepsilon)R\rceil$. These bounds squeeze the ratio of
the minimum accepted order to $R$ to one as $a\to\infty$.
-/

/-- Both minimum-order asymptotics apply to the very same initial error of zero. -/
theorem orders_scales :
    Tendsto (fun a => (minimumOrder (CoarseAt a 0) : ℝ) / coarseScale a) atTop (𝓝 1) ∧
    Tendsto (fun a => (minimumOrder (FullAt a 0) : ℝ) / fullScale a) atTop (𝓝 1) := by
  constructor
  · apply coarse_uniform_law (fun _ => 0)
    exact Eventually.of_forall fun _ => ⟨le_rfl,by unfold coarseRadius; positivity⟩
  apply full_uniform_law (fun _ => 0)
  exact Eventually.of_forall fun _ => ⟨le_rfl,by unfold fullRadius; positivity⟩

/-! ## Divide the two laws

The denominators simplify to a single factor
$$
 G(a)=\frac{R_c}{R_f}=\frac{e^{2a}\log a}{12a^7}.
$$

The next proof divides two convergent functions. Both limits are one,
so the denominator is separated from zero eventually. The algebraic
identity only needs to hold for large $a$. Taking $a>1$ keeps
$\log a$ positive.
-/

/-- The quotient of the actual orders is asymptotic to the explicit factor. -/
theorem orders_zero :
    Tendsto (fun a =>
      (minimumOrder (CoarseAt a 0) : ℝ) / minimumOrder (FullAt a 0) /
        (exp (2*a)*log a / (12*a^7))) atTop (𝓝 1) := by
  obtain ⟨coarse,full⟩ := orders_scales
  have quotient := coarse.div full one_ne_zero
  rw [div_one] at quotient
  refine quotient.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with a ha
  have pa := zero_lt_one.trans ha
  have hl := log_pos ha
  simp only [Pi.div_apply,coarseScale,fullScale,div_div_eq_mul_div]
  field_simp
  ring

/-! ## Give both tests the same positive allowance

Could one test be winning because its starting data are more precise?
Set $b=a^{-2}$, $m=a+b$ and $U=b(e^a-1)$. Choose the same allowance
$$
 E_0=\tfrac12\exp(-m^2/4-mU/6-U^2/24)
$$
for both tests. This number is positive for every $a>0$ and tends to zero
as $a$ grows without bound. The full test eventually allows at least this much.
-/

/-- The full test eventually covers all of the chosen coarse radius. -/
theorem orders_shared_radius :
    ∀ᶠ a : ℝ in atTop, 0 < coarseRadius a ∧ coarseRadius a ≤ fullRadius a := by
  filter_upwards [radius_gain_limit.eventually (eventually_ge_atTop 1)] with a le
  have pos : 0 < coarseRadius a := by unfold coarseRadius; positivity
  exact ⟨pos,(one_le_div pos).mp le⟩

/-- At that positive radius the same asymptotic comparison survives. -/
theorem orders_shared_gap :
    Tendsto (fun a =>
      (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) /
        minimumOrder (FullAt a (coarseRadius a)) / orderGain a) atTop (𝓝 1) := by
  have coarse := coarse_radius_law
  have full := full_uniform_law coarseRadius
    (orders_shared_radius.mono fun _ h => ⟨h.left.le,h.right⟩)
  exact ratio_from_laws coarse full

/-- Any prescribed factor is eventually exceeded, even with arbitrary finite subdivision. -/
theorem orders_exceed (factor : ℝ) :
    ∀ᶠ a : ℝ in atTop,
      factor < (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) /
        minimumOrder (FullAt a (coarseRadius a)) := by
  have large := ratio_diverges (r := fun a => minimumOrder (CoarseAt a (coarseRadius a)))
    (s := fun a => minimumOrder (FullAt a (coarseRadius a))) orders_shared_gap
  exact large.eventually (eventually_gt_atTop factor)

/-! ## What follows for the actual fluid?

For sufficiently large $a$ the full test certifies a whole ball of
smooth, real, mean-zero, divergence-free periodic disturbances, even
ones depending on all three coordinates. Its radius in $X$ is
$e^{-a^2/4}/2$.
-/

/-- A passing test provides a global solution and velocity uniqueness. -/
theorem orders_physical : ∀ᶠ a : ℝ in atTop, ∀ w : Wind,
    SpatialPerturbation (exp (-(a^2)/4)/2) w →
    NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 (1/a^2) + w) :=
  full_physical

/-! ### A different scalar test {fold}

The note also compares a scalar Sobolev error equation with quadratic
term $0.438 Y^2$ and zero starting error. For that specified equation the
least order allowing a global scalar bound grows linearly, with slope
$C/\log C$ for $C=\sqrt{4\pi^3}(0.438+0.323)$. This claim concerns
the scalar equation alone.
-/

/-- The separate scalar control problem has a linear minimum order. -/
theorem orders_scalar :
    Tendsto (fun a => (minimumOrder (fourierControl a) : ℝ) / a) atTop
      (𝓝 (sobolevConstant / log sobolevConstant)) :=
  exact_fourier_law

/-! ## Scope and source

The ratio compares orders of approximations. It does not measure running
time. Restarting with a different approximation or changing the order
between intervals lies outside the comparison.

In the accompanying `PeriodicFlow` directory, `CoarseLaw.lean` and
`FullRadius.lean` combine the upper and lower bounds. `OrderRatio.lean`
has the quotient argument and `OrderGain.lean` compares the radii.
`FullPhysical.lean` and `ExactEstimator.lean` treat the two final claims.
-/

end PeriodicFlow.Notebooks
