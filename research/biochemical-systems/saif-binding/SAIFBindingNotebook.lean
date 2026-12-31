import SAIF.Equilibrium
import SAIF.ExactRecovery
import SAIF.LastSwitch
import SAIF.Nested
import SAIF.Total

/-! # How much binding can free output tolerate?

A sensor-based antithetic integral feedback (sAIF) loop responds to free
output $y$. New sites can bind some of it. How much capacity can
appear at once if $y$ must stay within 10% of the target of 2?
A stationary calculation admits over 18 times as much capacity as
the test along the actual response. Even the sum of free and bound
output can rise during a deficit in $y$.

## The model and the clock

The five coordinates are precursor $x$, free output $y$, two
controller pools $z_1,z_2$, and bound output $c$. They start at zero.
At a real time $\tau\in[14,87]$ the capacity changes permanently
from zero to $L\ge0$. The state is continuous. All quantities are
dimensionless and the run ends at absolute time 100.

With $L$ denoting the capacity in the current phase, write
$b=y(L-c)-c$ and $u=3.16129\,\kappa/(\kappa+z_2)$ with
$\kappa=0.147261$. The equations in `SAIF.Model` are
$$
\begin{aligned}
x'&=u-x, & y'&=x-y-b, & c'&=b-c/5,\\
z_1'&=2-8z_1z_2-0.03z_1, &
z_2'&=y-8z_1z_2-0.03z_2 .
\end{aligned}
$$
The sites start empty. Binding to vacant sites contributes $y(L-c)$
and dissociation subtracts $c$ in $b$. There is also a separate loss
of bound output at rate $c/5$.

In Lean the coordinates are numbered from zero. Thus `X t 1` is
$y(t)$ and `X t 4` is $c(t)$. A `LoadBounds` solution satisfies
the equations on both phases with one-sided derivatives at the
switch. It is physical and unique through time 100 among solutions
with positive supply denominator.
-/

namespace SAIF.Notebook
open Set

/-! ## Which output changes?

At the switch the slope of $y$ drops by $Ly$. The opposite change
in the slope of $c$ cancels it in the total $y+c$. The total has
no corresponding jump in its slope. Equal weighting here is a
mathematical choice. It says nothing about the response of an
experimental reporter.
-/

/-- The same binding term has opposite signs in the two balances. -/
theorem binding (p : State) (L : ℝ) :
    field L p 1 - field 0 p 1 = -L * p 1 ∧
    field L p 1 + field L p 4 = p 0 - p 1 - p 4/5 := by
  exact binding_balance p L

/-! ## One threshold for the entire response

Let $C(\tau)$ be the largest admissible capacity, written
`boundary τ`. Test every time in the closed interval $[\tau,100]$.
For capacities up to 0.36, comparison of two trajectories at
equal elapsed times orders the free outputs during the critical
window. A separate inequality in `SAIF.LargeLoad` excludes all
larger capacities. No ordering for all future times is required.

The trajectory below exists for every allowed switch and capacity.
At equality it touches 1.8 just once, with zero slope. Above the
boundary a strict shortfall occurs within 0.9 units.
-/

/-- The free-output band is met exactly up to the inclusive capacity limit. -/
theorem capacity_limit (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L) :
    ∃ X, LoadBounds τ L X ∧ X τ 1 ∈ Ioo (192/100:ℝ) (193/100) ∧ X τ 4 = 0 ∧
      ((∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ boundary τ) ∧
      (L = boundary τ → ∃ m ∈ Ioo (τ+1/2) (τ+3/5), X m 1 = 9/5 ∧
        field L (X m) 1 = 0 ∧ ∀ t ∈ Icc τ 100, t ≠ m → 9/5 < X t 1) ∧
      (boundary τ < L → ∃ t ∈ Icc τ (τ+9/10), X t 1 < 9/5) := by
  obtain ⟨X,hx⟩ := load_exists τ L hτ hL
  obtain ⟨start,empty⟩ := before_loading hτ hx
  refine ⟨X,hx,start,empty,safe_iff hτ hL hx,?_,((boundary_spec hτ).2 L hL X hx).2.2⟩
  intro eq
  subst L
  obtain ⟨m,hm,zero,touch,rest⟩ := boundary_touch hτ hx
  exact ⟨m,hm,touch,zero,rest⟩

/-- The band criterion itself determines a unique nonnegative threshold. -/
theorem unique_limit (τ : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) :
    ∃! c : ℝ, 0 ≤ c ∧ ∀ L ≥ 0, ∀ X, LoadBounds τ L X →
      ((∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ c) := by
  have pos : 0 ≤ boundary τ := by linarith [(boundary_range hτ).1]
  refine ⟨boundary τ,⟨pos,fun _ hL _ hx => safe_iff hτ hL hx⟩,?_⟩
  rintro c ⟨hc,criterion⟩
  obtain ⟨X,hx⟩ := load_exists τ c hτ hc
  obtain ⟨Y,hy⟩ := load_exists τ (boundary τ) hτ pos
  exact le_antisymm ((safe_iff hτ hc hx).mp ((criterion c hc X hx).mpr le_rfl))
    ((criterion _ pos Y hy).mp ((safe_iff hτ pos hy).mpr le_rfl))

/-! Initially $y=0$. Requiring the band from time zero would fail
immediately. From time 3 to the switch, the unloaded solution is
already in band. Extending the test back to time 3 gives the same
classification.
-/

/-- Once startup is over the threshold is unchanged. -/
theorem after_startup (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L)
    {X : ℝ → State} (hx : LoadBounds τ L X) :
    (∀ t ∈ Icc (3:ℝ) 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ boundary τ := by
  exact from_three hτ hL hx

/-! ## Waiting reduces the margin

The common annihilation term cancels in the controller difference,
$$
 (z_1-z_2)'=2-y-0.03(z_1-z_2).
$$
The unloaded controller is still changing when the sites appear.
`SAIF.DecayCone` compares combinations of rates to the rate
of decrease of this difference. `SAIF.DelayOrder` compares responses
at matched elapsed times.
The resulting decrease is strict, even when the change is small.
-/

/-- The boundary is continuous, strictly decreasing and bracketed at both ends. -/
theorem moving_edge :
    ContinuousOn boundary (Icc (14:ℝ) 87) ∧
    StrictAntiOn boundary (Icc (14:ℝ) 87) ∧
    boundary 14 ∈ Ioo (3467/10000:ℝ) (3468/10000) ∧
    boundary 87 ∈ Ioo (3435/10000:ℝ) (3436/10000) := by
  exact ⟨boundary_continuous,boundary_decreases,endpoint_brackets⟩

/-- When the switch time is unknown, the latest permitted switch is decisive. -/
theorem all_load_times (L : ℝ) (hL : 0 ≤ L) :
    (∀ τ ∈ Icc (14:ℝ) 87, ∃ X, LoadBounds τ L X ∧
      ∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ boundary 87 := by
  have last : (87:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  constructor
  · intro h
    obtain ⟨_,hx,all⟩ := h 87 last
    exact (safe_iff last hL hx).mp all
  · intro le τ hτ
    obtain ⟨X,hx⟩ := load_exists τ L hτ hL
    exact ⟨X,hx,(safe_iff hτ hL hx).mpr (le.trans (boundary_decreases.antitoneOn hτ last hτ.2))⟩

/-! ## One capacity, two answers

Take $L=0.345$. A switch at 15.6 meets the band. With a switch
at 15.8, free output falls below 1.8 within 0.9 units. The last
admissible switch lies strictly between these times and is itself
admissible. Only the signs of the margins are needed.
-/

/-- At capacity 0.345 there is a last admissible switch. -/
theorem worked_example :
    ∃ t ∈ Ioo (156/10:ℝ) (158/10), ∀ τ ∈ Icc (14:ℝ) 87,
      ∃ X, LoadBounds τ (345/1000) X ∧
        ((∀ s ∈ Icc τ 100, X s 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ τ ≤ t) := by
  obtain ⟨t,⟨ht,hit⟩,_⟩ := last_switch
  refine ⟨t,ht,?_⟩
  intro τ hτ
  obtain ⟨X,hx⟩ := load_exists τ (345/1000) hτ (by norm_num)
  exact ⟨X,hx,safe_until hτ ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by norm_num) hit hx⟩

/-- The same load gives opposite outcomes on either side of the cutoff. -/
theorem switch_pair :
    (∃ X, LoadBounds (156/10) (345/1000) X ∧
      ∀ t ∈ Icc (156/10:ℝ) 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ∧
    (∃ Y, LoadBounds (158/10) (345/1000) Y ∧
      ∃ s ∈ Icc (0:ℝ) (9/10), Y (158/10+s) 1 < 9/5) := by
  obtain ⟨t,ht,ok⟩ := worked_example
  obtain ⟨X,hx,good⟩ := ok (156/10) (by norm_num)
  obtain ⟨Y,hy,_⟩ := ok (158/10) (by norm_num)
  exact ⟨⟨X,hx,good.mpr (ht.1).le⟩,⟨Y,hy,at_158 Y hy⟩⟩

/-! ## The deficit can be hidden

Let $\Delta=L-C(\tau)>0$ with $L\le0.36$. The depth below 1.8
lies between $0.28\Delta$ and $0.42\Delta$. Comparing the two sides
of the trough to parabolas bounds the squared duration by
$3\Delta\le(b-a)^2\le24\Delta$. Thus depth scales with excess
capacity and duration with its square root, within these bounds.

There is just one open deficit interval $(a,b)$. The total is in
the narrower range $(1.9,2.2)$ for the whole loaded phase and rises
strictly throughout $[a,b]$. The upper endpoint 0.36 is included.
-/

/-- Depth, duration, unique minimum and a rising total on the same run. -/
theorem near_onset (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) :
    ∃ X, LoadBounds τ L X ∧
      (∀ t ∈ Icc τ 100, X t 1 + X t 4 ∈ Ioo (19/10:ℝ) (11/5)) ∧
      ∃ m ∈ Ioo (τ+52/100) (τ+595/1000), (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
        (28/100*(L-boundary τ) ≤ 9/5-X m 1 ∧ 9/5-X m 1 ≤ 42/100*(L-boundary τ)) ∧
        ∃ a ∈ Ioo (τ+3/10) m, ∃ b ∈ Ioo m (τ+9/10), X a 1 = 9/5 ∧ X b 1 = 9/5 ∧
          (∀ t ∈ Icc τ 100, X t 1 < 9/5 ↔ t ∈ Ioo a b) ∧
          StrictMonoOn (fun t => X t 1 + X t 4) (Icc a b) ∧
          (3*(L-boundary τ) ≤ (b-a)^2 ∧ (b-a)^2 ≤ 24*(L-boundary τ)) := by
  have n : L ∈ Icc (33/100:ℝ) (36/100) :=
    ⟨((boundary_range hτ).1).trans (hL.1).le,hL.2⟩
  have small : L ∈ Icc (0:ℝ) (36/100) := ⟨by linarith [n.1],n.2⟩
  obtain ⟨X,hx⟩ := load_exists τ L hτ small.1
  obtain ⟨m,hm,least,depth,a,ha,b,hb,A,B,gap,_,duration⟩ := onset hτ hL hx
  refine ⟨X,hx,total_small hτ small hx,m,hm,least,depth,a,ha,b,hb,A,B,?_,
    ((rising_total hτ n hx).1).mono (Icc_subset_Icc (ha.1).le (hb.2).le),duration⟩
  intro t ht
  rw [← gap t ht]
  constructor
  · exact fun lt h => lt.not_ge h.1
  · intro outside
    by_contra! lower
    have H := ((total_small hτ small hx) t ht).2
    exact outside ⟨lower,by linarith [(hx.after t ht 4).1]⟩

/-- On the deficit interval the total also exceeds its switching value. -/
theorem above_switch (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) {X : ℝ → State} (hx : LoadBounds τ L X) :
    ∃ a b, τ+3/10 < a ∧ a < b ∧ b < τ+9/10 ∧
      (∀ t ∈ Icc τ 100, X t 1 < 9/5 ↔ t ∈ Ioo a b) ∧
      StrictMonoOn (fun t => X t 1 + X t 4) (Icc a b) ∧
      ∀ t ∈ Icc a b, X τ 1 + X τ 4 < X t 1 + X t 4 := by
  exact (hidden_interval hτ hL hx).2

/-! ## A larger change in capacity

For $1.9\le L\le2.1$, the unique post-switch minimum of free
output occurs between 0.5 and 0.6 units after loading. At this minimum
free output is down more than 29% from its switch value and the
total is up more than 6%. The total lies in $(1.9,2.2)$ during
the first 0.6 units. For these larger capacities the proved bound
on the total ends there.
-/

/-- A separate comparison covers five percent variation around capacity two. -/
theorem five_percent_load (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Icc (19/10:ℝ) (21/10)) :
    ∃ X, LoadBounds τ L X ∧ DeepDip τ L X ∧ Opposed τ X (29/100) (6/100) := by
  obtain ⟨X,hx⟩ := load_exists τ L hτ (by linarith [hL.1])
  exact ⟨X,hx,five_percent hτ hL hx,opposed_large hτ hL hx⟩

/-! At exactly $L=2$ we can narrow the range for $y$ on the
window containing the minimum. The common switch value is
between 1.92 and 1.93. Free output loses more than $5/16$
(31.25%) but less than one third. The total is above 2.05 at
that same instant. This comparison of two times does not imply
a monotone increase from the switch.
-/

/-- Opposite changes in free and total output at the same unique minimum. -/
theorem opposed_at_two (τ : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87)
    {X : ℝ → State} (hx : LoadBounds τ 2 X) :
    ∃ m ∈ Ioo (τ+1/2) (τ+3/5), (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
      X m 1 ∈ Ioo (13/10:ℝ) (33/25) ∧
      X m 1 + X m 4 ∈ Ioo (205/100:ℝ) (11/5) ∧
      (X τ 1 - X m 1) / X τ 1 ∈ Ioo (5/16:ℝ) (1/3) ∧
      6/100 * (X τ 1 + X τ 4) < X m 1 + X m 4 - (X τ 1 + X τ 4) := by
  exact trough_at_two hτ hx

/-! ## Duration versus time to recovery

The free output first crosses down within 0.1 units after loading.
Its lasting return occurs between 2.7 and 2.9 units after loading.
The time below the band starts at the downward crossing, so its
duration has the distinct bounds 2.6 and 2.9. The set `stays τ X`
contains the times from which the free output remains in the
closed band through time 100.
-/

/-- The lasting return is the right endpoint of the only excursion. -/
theorem fixed_recovery (τ : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87)
    {X : ℝ → State} (hx : LoadBounds τ 2 X) :
    ∃ d ∈ Ioo τ (τ+1/10), ∃ r ∈ Ioo (τ+27/10) (τ+29/10),
      r-d ∈ Ioo (13/5:ℝ) (29/10) ∧ X d 1 = 9/5 ∧ X r 1 = 9/5 ∧
      IsLeast (stays τ X) r ∧
      ∀ t ∈ Icc τ 100, X t 1 < 9/5 ↔ t ∈ Ioo d r := by
  obtain ⟨d,hd,r,hr,duration,A,B,first,gap⟩ := return_at_two hτ hx
  refine ⟨d,hd,r,hr,duration,A,B,first,?_⟩
  intro t ht
  rw [← gap t ht]
  constructor
  · exact fun lt h => lt.not_ge h.1
  · intro outside
    by_contra! lower
    have H := (five_percent hτ (by norm_num) hx).1 t ht
    exact outside ⟨lower,by linarith [H.2]⟩

/-! ## What equilibrium misses

Set $z=z_2$ in a stationary solution. The controller equations give
$z_1=2/(8z+0.03)$ and $y=2+0.03(z-z_1)$. The binding and total
balances require
$$
  c=\frac{Ly}{y+1.2},\qquad u=y+\frac c5.
$$
The right side of the last balance increases with $z$ while
supply decreases. The equilibrium is unique in the physical region.
Throughout the small range containing every transient threshold,
its free output lies well inside the tolerance band.
-/

/-- The equilibrium free output barely changes across the transient thresholds. -/
theorem stationary_reading (L : ℝ) (hL : L ∈ Icc (0.3435:ℝ) 0.3468)
    (p : State) (hp : physical L p) (ep : field L p = 0) :
    p 1 ∈ Ioo (1.92238:ℝ) 1.92243 := by
  exact equilibrium_near_transition hL hp ep

/-! At the limiting equilibrium $y=1.8$, occupancy is $0.6L$.
The corresponding capacity $E$ satisfies
$18.6\,C(\tau)<E<18.8\,C(\tau)$ for every permitted switch.
The proof compares stationary solutions with finite trajectories.
No convergence claim or physical calibration is involved.
-/

/-- The equilibrium criterion admits between 18.6 and 18.8 times the capacity. -/
theorem stationary_capacity :
    ∃ E ∈ Ioo (6.454420:ℝ) 6.454421,
      (∀ τ ∈ Icc (14:ℝ) 87, 18.6*boundary τ < E ∧ E < 18.8*boundary τ) ∧
      ∀ L ≥ 0, (∃! p, physical L p ∧ field L p = 0) ∧
        ∀ p : State, physical L p → field L p = 0 → (p 1 ∈ Icc (9/5:ℝ) (11/5) ↔ L ≤ E) := by
  obtain ⟨E,he,spec⟩ := equilibrium_threshold
  refine ⟨E,he,?_,?_⟩
  · intro τ hτ
    obtain ⟨a,b⟩ := (boundary_spec hτ).1
    constructor <;> linarith [he.1,he.2]
  · intro L hL
    refine ⟨equilibrium_unique hL,?_⟩
    intro p hp ep
    obtain ⟨y,_,_,low⟩ := spec L hL p hp ep
    constructor
    · intro within
      by_contra! h
      linarith [within.1,low.mpr h]
    · intro le
      refine ⟨?_,by linarith [y.2]⟩
      by_contra! lt
      exact le.not_gt (low.mp (by linarith))

end SAIF.Notebook
