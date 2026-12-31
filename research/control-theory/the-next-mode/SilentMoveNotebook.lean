import SilentMove.Exact
import SilentMove.Example

/-! # The next mode rings

Slide a support carrying two independent masses on springs. The second
mass oscillates twice as fast as the first. Start at rest and move forward
by $\pi$ at speed at most one. How soon can both masses be at rest again
at the new position? And what would happen to a third mass oscillating
three times as fast as the first?

Use one period $[0,2\pi]$ of the slowest mode. A **command** is any
integrable velocity $0\le u\le1$ supported in a centered window of
length $T$. Waiting before or after a move rotates any residual vibration
without changing its amplitude. Switching can be arbitrarily frequent.
Acceleration is unrestricted. The modes are linear and undamped.

For angular frequency $k$, let $x$ be support position minus mass position
and let $ky$ be mass velocity. The equations are
$$
x'=u-ky,\qquad y'=kx,\qquad x(0)=y(0)=0.
$$
The equations hold almost everywhere and both state components are
absolutely continuous. At the end we measure squared amplitude $x^2+y^2$.
-/

namespace SilentMove.Notebook
open Real MeasureTheory Set

/-- All input profiles have a solution, unique on the observation interval. -/
theorem motion {T : ℝ} {u : ℝ → ℝ} (h : Command T u) (k : ℝ) :
    ∃ x y, Solution u k x y ∧
      ∀ v w, Solution u k v w → EqOn v x window ∧ EqOn w y window :=
  well_posed h.integrable k

/-! ## The exact time

Index the last mode to silence by $n-1$. For a target distance $D$ in
$(0,2\pi]$, the minimum time is
$$
T_* = 2\pi - (2\pi-D)/n.
$$
This gives $5\pi/3$ for the two masses. The construction is to move
at full speed for $D/n$ at a time, with starts spaced $2\pi/n$ apart.
Each mode sees equally spaced phases around the circle,
possibly with repeats. Their contributions sum to zero.
-/

/-- A necessary and sufficient condition, with no restriction on the number of pulses. -/
theorem deadline {n : ℕ} {D : ℝ} (hn : 0 < n) (hl : 0 < D) (hr : D ≤ turn) (T : ℝ) :
    (∃ u, Command T u ∧ Quiet n u ∧ distance u = D) ↔ turn - (turn-D)/n ≤ T :=
  minimum_time hn hl hr T

/-- The equal bursts actually achieve the deadline. -/
theorem schedule {n : ℕ} {D : ℝ} (hn : 0 < n) (hl : 0 ≤ D) (hr : D ≤ turn) :
    Command (turn - (turn-D)/n) (comb n ((turn-D)/2)) ∧
    Quiet n (comb n ((turn-D)/2)) ∧ distance (comb n ((turn-D)/2)) = D :=
  attainment hn hl hr

/-! ## Why faster profiles fail

Write $a=(2\pi-T)/2$. For $0<na<\pi$ the sign of
$$
P(t)=\sin(a)\frac{\cos(na)-\cos(nt)}{\cos(a)-\cos(t)}
$$
on the allowed interval says where to move. The apparent singularities
disappear since this is a trigonometric polynomial of degree $n-1$.
Its constant term is $\sin(na)$. Every quiet profile has zero integral
against its nonconstant terms. Thus maximizing the weighted integral
maximizes distance. Move precisely where $P$ is positive.

In fact the integral of $|P|$ times the speed discrepancy gives the exact
loss, after accounting for a weighted sum of the signed final positions.
The identity also covers commands that miss their targets.
-/

/-- A weighted discrepancy identity. -/
theorem loss {n : ℕ} {a : ℝ} {u : ℝ → ℝ} (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) :
    (∫ t in (0:ℝ)..turn, penalty n a u t) =
      sin (n*a) * (turn - 2*(n*a) - distance u) - leakage n a u :=
  deficit hn ha hp hu

/-- All fastest controls agree except on sets of measure zero. -/
theorem forced_shape {n : ℕ} {a : ℝ} {u : ℝ → ℝ} (hn : 0 < n) (ha : 0 < a)
    (hp : (n:ℝ)*a < π) (hu : Command (duration a) u) (hq : Quiet n u)
    (he : distance u = turn - 2*(n*a)) :
    u =ᵐ[volume.restrict (Icc 0 turn)] comb n (n*a) :=
  rigidity hn ha hp hu hq he

/-! ## The price of the last cancellation

At frequency $n$ all bursts are in phase. Their total contribution has
magnitude $2\sin(D/2)$. No other speed profile of the same distance
can do better at exciting that mode within one period, even if it is free
to disturb every other mode. To see the upper bound, project the residual
in any direction. Among all portions of the circle with a prescribed
length, the projection is largest on an arc centered on the chosen direction.
-/

/-- The residual of the very next oscillator reaches its largest possible value. -/
theorem maximal_next {n : ℕ} {u : ℝ → ℝ} {D : ℝ} (hn : 0 < n) (hl : 0 < D) (hr : D < turn)
    (hu : Command (turn - (turn-D)/n) u) (hq : Quiet n u) (hd : distance u = D) :
    residual u n = (2*sin (D/2))^2 ∧
    ∀ v, Command turn v → distance v = D → residual v n ≤ residual u n := by
  have he := next_mode hn hl hr hu hq hd
  exact ⟨he, fun _ h h' => (largest hn h h' hl.le hr.le).trans_eq he.symm⟩

/-- The measured squared amplitude is precisely the quantity bounded above. -/
theorem measurement {n : ℕ} {u x y : ℝ → ℝ} (hu : IntegrableSpeed u)
    (h : Solution u n x y) : (x turn)^2 + (y turn)^2 = residual u n :=
  physical_residual hu h

/-! ## If we wait a little longer

Multiplying the loss integrand by $\cos(a)-\cos(t)$ isolates the next
mode. This factor lies between zero and $1+\cos(a)$ on the movement
window, so a small loss still forces a response. For the two masses the
fastest move excites the third mode to amplitude 2. At one percent extra
time, every command keeping the first two modes silent still leaves
amplitude at least 1.3. This last number is a lower bound.
-/

/-- A universal signed displacement bound for longer windows. -/
theorem tradeoff {n : ℕ} {a : ℝ} {u : ℝ → ℝ} (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) (hq : Quiet n u) :
    sin a * (C u n + 2*sin (n*a)) ≤ price n a * (turn-2*(n*a)-distance u) :=
  delay hn ha hp hu hq

/-- A concrete lower bound on squared amplitude after a one percent time extension. -/
theorem third_mass {u x y : ℝ → ℝ} (hu : Command (101/100 * (5*π/3)) u)
    (hq : Quiet 3 u) (hd : distance u = π) (h : Solution u 3 x y) :
    (13/10:ℝ)^2 ≤ (x turn)^2 + (y turn)^2 := by
  have hs : Solution u (↑(3:ℕ)) x y := by simpa using h
  rw [physical_residual hu.integrable hs,residual]
  nlinarith [extra_percent hu hq hd,sq_nonneg (S u 3)]

/-! ## Exactly what one percent buys

We can now replace that lower bound by a sharp answer. For the third
mode the possible amplitudes fill the interval from
$2\sin(\pi/15)/\sin(11\pi/120)$ to 2. The smaller number lies strictly
between 1.464 and 1.465. At five percent extra time the third mode can
be completely quiet. The fastest command still fits every longer window,
so the upper endpoint stays at 2. -/

/-- The complete set of squared amplitudes, with both endpoints attained. -/
theorem one_percent :
    residuals 3 π (101/100 * (5*π/3)) =
      Icc ((2*sin (π/15)/sin (11*π/120))^2) 4 := one_percent_exact

/-- Rational enclosure for the minimum amplitude. -/
theorem bracket : 1.464 < (2:ℝ)*sin (π/15)/sin (11*π/120) ∧
    (2:ℝ)*sin (π/15)/sin (11*π/120) < 1.465 := one_percent_bracket

/-- Five percent buys the option of complete cancellation. -/
theorem five_percent : residuals 3 π (105/100*(5*π/3)) = Icc 0 4 := by
  have he := range_late (n := 3) (by decide) pi_pos
    (by unfold turn; linarith [pi_pos]) (T := 105/100*(5*π/3)) (by norm_num [turn]; linarith)
  norm_num at he ⊢
  exact he

/-! ## The whole tradeoff

Let $A=\pi-D/2$ and $a=\pi-T/2$. Suppose $0<A<\pi$ and
$na<A\le(n+1)a$. These are the times strictly after the earliest
move and up to the first instant the next mode can also be quiet. Put

$$b=\frac{\sin(((n+1)a-A)/2)}{\sin((A-(n-1)a)/2)}.$$

The smallest amplitude is $2b\sin A$. To attain it, take $z=e^{it}$
and move at full speed precisely where
$\operatorname{Re}(z^n(z+b)/(1+bz))<\cos A$.

Why this particular change of phase? The analytic map on the unit disk
has no terms below degree $n$ and its coefficient at degree $n$ is $b$.
The mean value property transfers this fact to the switched command
by polynomial approximation. The first possible switch occurs at the
prescribed edge of the window. Clearing the positive denominator of the
test and dividing by $\cos a-\cos t$ leaves a trigonometric polynomial
of degree $n$. Integrating its sign comparison leaves just the distance
and the final displacement of the next mode. A continuous mixture of
the minimizing and maximizing commands realizes all values in between.
-/

/-- This statement covers the transition for every positive integer n. -/
theorem tradeoff_exact {n : ℕ} {a A : ℝ} (hn : 0 < n) (hl : (n:ℝ)*a < A)
    (hr : A ≤ ((n:ℝ)+1)*a) (hp : A < π) (ha : 0 < A) :
    residuals n (turn-2*A) (duration a) =
      Icc ((2*(sin (((n+1:ℝ)*a-A)/2)/sin ((A-(n-1:ℝ)*a)/2))*sin A)^2)
        ((2*sin A)^2) := by
  have h : CircleGate.Gap n A a := ⟨hn,hl,hr,hp,ha⟩
  rw [range_gap h,ratio_sine h]

/-- At later times every squared amplitude from zero to the ceiling is possible. -/
theorem full_range {n : ℕ} {D T : ℝ} (hn : 0 < n) (hl : 0 < D) (hr : D < turn)
    (ht : turn - (turn-D)/(↑(n+1:ℕ):ℝ) ≤ T) :
    residuals n D T = Icc 0 ((2*sin (D/2))^2) := range_late hn hl hr ht

end SilentMove.Notebook
