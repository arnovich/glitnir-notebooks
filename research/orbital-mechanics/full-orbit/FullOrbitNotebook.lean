import FullOrbit.Intervals

/-! # One orbit is the exact limit for two bursts

Suppose we know how much mass a star has lost, its maximum rate of
loss, and the final radius, signed radial velocity and swept angle of
an initially circular test planet. Can we always reproduce those readings
with at most two bursts at the maximum rate?

Yes, up to and including one initial orbital period. At every later
deadline there are three bursts that no pair can match. The word
**always** matters. Many individual winds still have matches later.

## A clock set by the initial orbit

Set the initial gravitational parameter, radius and specific angular
momentum to one. The initial period is $2\pi$. Let $q(t)$ be the
fraction lost by elapsed time $t$. The wind is isotropic and acts
without delay. We ignore recoil, tides, drag and other bodies.
$$
r'=p,\qquad p'=r^{-3}-(1-q)r^{-2},\qquad \theta'=r^{-2}.
$$
The radius stays positive. Initially $r=1$ and $p=\theta=q=0$.
The signed radial velocity is $p$. We count the entire angle swept
since time zero. The cap $F$ allows any history satisfying
$$
0\le q(t)-q(s)\le F(t-s),\qquad 0\le s\le t\le T.
$$
The final loss $Q=q(T)$ is less than one. The solution exists and is
unique even when the wind rate changes abruptly.
-/

namespace FullOrbit.Notebook
open OrbitLoss Wind Set Real

theorem solve {T F : ℝ} {q : ℝ → ℝ} (ht : 0 ≤ T) (hf : 0 < F)
    (d : Capped T F id q) (e : q T < 1) :
    ∃ θ r p, Newton T θ q r p ∧ ∀ φ R P, Newton T φ q R P →
      EqOn θ φ (Icc 0 T) ∧ EqOn r R (Icc 0 T) ∧ EqOn p P (Icc 0 T) :=
  LongWind.well_posed ht hf.le d e.le

/-! ## What counts as a pair

Wait for $d$, lose $a$ at rate $F$, wait for $b/F$, then lose $Q-a$
at rate $F$. Coast for the rest of the time. This gives the two
ordered intervals in the comparison below. Empty intervals and
touching intervals are allowed. Conversely every ordered pair of
intervals with this budget gives such a triple.
-/

theorem intervals {T F Q : ℝ} (hf : 0 < F) {q : ℝ → ℝ} :
    LongWind.Pulses T F q ∧ q T = Q ↔
      ∃ z ∈ parameters T F Q, EqOn q (pulse F Q z) (Icc 0 T) :=
  intervals_iff hf

/-! ## Why the endpoint is included

Compare two trajectories at equal swept angle. Each carries its own
clock $t$. If $x=1/r$, then in the angle variable
$$
x'=-p,\qquad p'=x-1+q,\qquad t'=1/x^2.
$$
The radius is at least one. Positive loss forces some strict delay,
so the swept angle $L$ is strictly less than a full turn even at the
deadline $2\pi$. Zero loss has only the constant zero history.
-/

theorem angle_bound {L : ℝ} (X : Arc L) (ht : X.t L ≤ 2*π) (hq : 0 < X.q L) :
    L < 2*π :=
  X.lt_period ht hq

/-! ## Comparing two winds

A switch changes which wind can run faster. The proof constructs a
test function that changes sign at the selected switches. Integrating
a difference of rates against that test then detects a mismatch.

This requires control of the zeros of solutions of a linear equation
whose coefficients depend on both orbits. The following separation
result gives the needed zero conditions for every positive cap.
The cap on each arc is still measured against its own elapsed time.
-/

theorem comparison {F L : ℝ} (hf : 0 < F) (X Y : Arc L)
    (h : L < 2*π) (a : X.t L ≤ 2*π) (b : Y.t L ≤ 2*π)
    (dx : Capped L F X.t X.q) (dy : Capped L F Y.t Y.q) :
    Separated (field X Y) :=
  criterion hf X Y h a b dx dy

/-! ## Exact matching

The switch comparisons rule out two distinct matching pairs. They
also allow small changes of the desired readings near a schedule with
all five legs of positive length before the deadline limit. Start
with such a pair at half the requested time. Gradually mix in the
desired wind while moving the observation time to the deadline.
Compactness supplies a match at the endpoint.

The pair reproduces loss, radius, signed radial velocity and swept
angle at the same deadline. Its cumulative history is unique on
the observed interval. Several triples can describe the same history.
-/

theorem compress {T F Q : ℝ} {q θ r p : ℝ → ℝ} (ht : T ∈ Icc 0 (2*π)) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ w ∈ parameters T F Q, ∀ other S U, Newton T other (pulse F Q w) S U →
        S T = r T → U T = p T → other T = θ T → EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) :=
  FullOrbit.compress ht hf hq hc d e n

/-! ## Three bursts just beyond one period

For $2\pi<T\le4\pi$ put $h=(T-2\pi)/4$. Lose mass at rate $F$ on
$[0,h]$, $[3h,2\pi+h]$ and $[2\pi+3h,T]$. The active time is $2\pi$.
For any $0<F\le h^3/20000$, every eligible pair has combined error
in radius and signed radial velocity greater than $Fh^3/10$.

For $T>4\pi$ a second construction gives a margin of $F/4$ whenever
$0<F\le 1/(10000T)$. The theorem below covers both constructions.
-/

theorem later {T F : ℝ} (ht : 2*π < T) (hf : F ∈ Ioc 0 (LongWind.allowance T)) :
    2*π*F < 1 ∧ 0 < LongWind.margin T F ∧ Capped T F id (LongWind.exampleWind T F) ∧
    LongWind.exampleWind T F T = 2*π*F ∧
    ∃ θ r p, Newton T θ (LongWind.exampleWind T F) r p ∧
    ∀ q φ R P, LongWind.Pulses T F q → q T = 2*π*F → Newton T φ q R P →
      LongWind.margin T F < |r T-R T| + |p T-P T| :=
  ⟨loss_lt_one ht hf, LongWind.margin_pos ht hf.1, LongWind.obstruction ht hf⟩

/-! ## The competitors exist

A pair can always spend the same budget here. For instance, run for
$\pi$ at the start and $\pi$ at the end. Every eligible pair has an
orbit. The positive error comes from where those orbits finish.
-/

theorem competitors {T F : ℝ} (ht : 2*π < T) (hf : F ∈ Ioc 0 (LongWind.allowance T)) :
    (∃ q, LongWind.Pulses T F q ∧ q T = 2*π*F) ∧
    ∀ q, LongWind.Pulses T F q → q T = 2*π*F →
      Capped T F id q ∧ ∃ angle R P, Newton T angle q R P :=
  LongWind.paired ht hf

/-! ## The exact threshold

The proposition `Universal T` asks only for existence for every
allowed cap, loss and wind at time $T$. Dropping uniqueness cannot
extend the guarantee past one initial period.
-/

theorem sharp {T : ℝ} (ht : 0 ≤ T) : Universal T ↔ T ≤ 2*π :=
  FullOrbit.sharp ht

end FullOrbit.Notebook
