import SaltPulse.Phenomenon

/-! # The same freshwater, in a different order

Two symmetric pulses spend the same time at each of two freshwater levels.
Both stay above the static tipping threshold for the entire pulse. When
the original forcing returns, one history recovers and the other reverses
the flow. Can we say exactly when the ordering matters?

We work with the fixed-temperature, equal-volume scalar reduction of the
Stommel box model. All quantities are nondimensional. Write $Y$ for the
salinity contrast, $F$ for freshwater forcing and $1-Y$ for signed transport.
In the original time $s$ the equation is
$$
\frac{dY}{ds}=F-Y|1-Y|.
$$
We choose $F=15/64$ at baseline. The forward branch has equilibria
$3/8$ and $5/8$. We start at $3/8$. At the end of the pulse a state
above $5/8$ leads to reversal under the restored forcing. Equality
leaves the state at the unstable equilibrium.

This is a calculation in a conceptual model. The numerical choices have
no calibration to the Atlantic Ocean.
-/

namespace SaltPulse.Notebook
open Set MeasureTheory Filter Example
open scoped Topology

/-! ## An exact pair

Put $x=8Y-4$ and $t=s/8$. Use $F=1/4+q/64$ during a pulse. Up to flow
reversal $x'=x^2+q$ in scaled time. For $x>4$ the sign switch changes
the equation to $x'=32-x^2+q$. The full equation is used in each run.

Let $r=2\arctan(1/2)$. The pulse lasts $3r$. The two forcing levels
are $65/256$ and $17/64$, corresponding to $q=1/4$ and $q=1$.

* High in the middle. Low for $r$, high for $r$, low for $r$.
* High at the edges. High for $r/2$, low for $2r$, high for $r/2$.

Switch values have no effect on the solution. The two pulses are symmetric
about the same midpoint. Their level histograms agree exactly, even when
the levels are transformed by an arbitrary real function before integration.
-/

/-- Equal histograms in the forcing variable of the original equation. -/
theorem equal_histograms (g : ℝ → ℝ) :
    IntervalIntegrable (g ∘ forcing ∘ highMiddle) volume 0 horizon ∧
    IntervalIntegrable (g ∘ forcing ∘ highEdges) volume 0 horizon ∧
    (∫ t in (0:ℝ)..horizon, g (forcing (highMiddle t))) =
      (∫ t in (0:ℝ)..horizon, g (forcing (highEdges t))) :=
  forcing_histogram g

/-- Symmetry remains true at the switches themselves. -/
theorem symmetry (t : ℝ) :
    highMiddle (horizon-t) = highMiddle t ∧ highEdges (horizon-t) = highEdges t :=
  matched_symmetry t

/-! With $q=v^2$, the clock $L_v(x)=\arctan(x/v)/v$ advances one unit
per unit time on the forward branch. Applying the arctangent addition
formula to each leg gives the exact state sequences
$$
-1 \longrightarrow -3/8 \longrightarrow 23/36 \longrightarrow 32/13,
\qquad
-1 \longrightarrow -1/3 \longrightarrow 3/17 \longrightarrow 23/31.
$$
Both final states are below the flow reversal point $x=4$. They fall
on opposite sides of the basin boundary $x=1$.
-/

/-- The auxiliary forward-branch calculation, with equal integrated excess. -/
theorem equal_exposures :
    ∃ T : ℝ, 0 < T ∧ ∃ q p x y : ℝ → ℝ,
      Solution T q x ∧ Solution T p y ∧
      (∫ t in (0:ℝ)..T, q t) = (∫ t in (0:ℝ)..T, p t) ∧
      x T = 32/13 ∧ y T = 23/31 := by
  obtain ⟨x,y,h,g,A,B⟩ := pair
  exact ⟨horizon,horizon_pos,highMiddle,highEdges,x,y,h,g,(same_histogram id).2.2,A,B⟩

/-! ## After the pulse

A run includes the entire release at baseline, starting continuously at the
terminal state of the pulse. On the forward side the squared distance to
$-1$ decays exponentially. On the other side the squared distance to
$\sqrt{31}$ also decays exponentially, including across the change in
transport direction. In salinity coordinates the two limits are $3/8$ and
$1/2+\sqrt{31}/8$. The second is greater than one.
-/

/-- The pulse with its high level in the middle leads to reversed flow.
The pulse with its high level at the edges recovers. -/
theorem opposite_limits :
    ∃ x y u v, Run horizon highMiddle x y ∧ Run horizon highEdges u v ∧
      salt (x horizon) = 21/26 ∧ salt (u horizon) = 147/248 ∧
      Tendsto (salt ∘ y) atTop (𝓝 reversedSalt) ∧ Tendsto (salt ∘ v) atTop (𝓝 (3/8)) :=
  salt_pair

/-! ## All pulse shapes

Choose $0<b<k$. For any integrable input $b^2\le q(t)\le k^2$ of duration
$T$, its total exposure determines equivalent times $W,R\ge0$ by
$$
T=W+R,\qquad \int_0^T q(t)\,dt=Wb^2+Rk^2.
$$
For two-level inputs these are the actual low and high times. The theorem
allows intermediate levels, discontinuous histories and arbitrary switching.
-/

/-- Both stages exist and are unique on their respective time domains. -/
theorem unique_run {b k W R : ℝ} {q : ℝ → ℝ} (hT : 0 ≤ W+R) (a : Admissible b k W R q) :
    ∃ x y, Run (W+R) q x y ∧
      ∀ u v, Run (W+R) q u v → EqOn x u (Icc 0 (W+R)) ∧ EqOn y v (Ici 0) :=
  run_well_posed hT a

/-! ## Why there are two thresholds

Fix $z\in[0,1]$. At a state $x$ between $-1$ and $1$, the weighted
exposure per unit of progress is
$$
\frac{z^2+q}{x^2+q}.
$$
For fixed $x$, this is monotone in $q$, with its direction changing at
$|x|=z$. Integrating the smaller and larger endpoint values over the state
gives two bounds for the same weighted exposure $z^2 T+\int q$.

The lower bound is attained by putting the high level in the middle.
The upper bound is attained by putting the low level in the middle.
The switching locations $c,e\in[0,1]$ solve
$$
W=2(L_b(1)-L_b(c))=2L_b(e).
$$
They exist whenever $0\le W\le 2L_b(1)$. The theorem quantifies over
all admissible histories. Reversal means convergence to the equilibrium
with negative transport after the original forcing returns.
-/

/-- Some history reverses exactly above the first threshold.
Every history reverses exactly above the second. -/
theorem sharp_thresholds {b k W R c e : ℝ} (hb : 0 < b) (hk : b < k)
    (hw : 0 ≤ W) (hr : 0 ≤ R) (hc : c ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (C : W = 2*(travel b 1 - travel b c)) (E : W = 2*travel b e) :
    ((∃ q, Admissible b k W R q ∧ Reversal (W+R) q) ↔ 2*travel k c < R) ∧
    ((∀ q, Admissible b k W R q → Reversal (W+R) q) ↔ 2*(travel k 1 - travel k e) < R) :=
  reversal_thresholds hb hk hw hr hc C he E

/-- For every interior low time the two thresholds are strictly separated. -/
theorem nonempty_gap {b k W : ℝ} (hb : 0 < b) (hk : b < k) (hw : 0 < W)
    (hmax : W < 2*travel b 1) :
    ∃ c ∈ Icc (0:ℝ) 1, ∃ e ∈ Icc (0:ℝ) 1,
      W = 2*(travel b 1 - travel b c) ∧ W = 2*travel b e ∧
      2*travel k c < 2*(travel k 1 - travel k e) := by
  obtain ⟨c,hc,e,he,C,E⟩ := switches hb hw.le hmax.le
  exact ⟨c,hc,e,he,C,E,positive_gap hb hk hw hmax hc C E⟩

/-- Every point strictly between the two curves admits both outcomes. -/
theorem different_orders {b k W R c e : ℝ} (hb : 0 < b) (hk : b < k)
    (hw : 0 ≤ W) (hr : 0 ≤ R) (hc : c ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (C : W = 2*(travel b 1 - travel b c)) (E : W = 2*travel b e)
    (L : 2*travel k c < R) (U : R < 2*(travel k 1 - travel k e)) :
    ∃ x y u v,
      Run (W+R) (sandwich b k W R) x y ∧
      Run (W+R) (sandwich k b R W) u v ∧
      Tendsto (salt ∘ y) atTop (𝓝 reversedSalt) ∧ Tendsto (salt ∘ v) atTop (𝓝 (3/8)) :=
  opposed hb hk hw hr hc C he E L U

/-- Beyond the entire low-only travel time every admissible pulse reverses. -/
theorem long_exposure {b k W R : ℝ} (hb : 0 < b) (hk : b < k)
    (hw : 2*travel b 1 < W) (hr : 0 ≤ R) :
    ∀ q, Admissible b k W R q → Reversal (W+R) q :=
  always_reverses hb hk hw hr

/-! A pulse that only reaches the unstable equilibrium leaves the state
there. This is why both reversal thresholds use strict inequalities.
The companion theorem full_thresholds also covers non-strict reachability.
-/
end SaltPulse.Notebook
