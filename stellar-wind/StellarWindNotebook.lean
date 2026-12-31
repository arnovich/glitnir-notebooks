import HalfOrbit
import Reversal

/-! # Can reversing two bursts let a planet escape?

Take an initially circular test orbit. The central star loses mass
isotropically. Use units in which the initial radius, gravitational
parameter and specific angular momentum are all one. The initial
period is $2\pi$. Time measures elapsed time, and $q(t)$ is the
cumulative fraction of the initial mass lost by time $t$.

The predicate `Newton T θ q r p` means that radius stays positive and
the continuous trajectories solve
$$
\theta'=r^{-2},\qquad r'=p,\qquad
p'=r^{-3}-(1-q)r^{-2}
$$
on the interior of the observation interval. Initially $r=1$ and
$p=\theta=0$. The signed radial velocity is $p$. The angle counts all
the motion since time zero.

For $0\leq s\leq t\leq T$ the condition `Capped T F id q` requires
$0\leq q(t)-q(s)\leq F(t-s)$, with $q(0)=0$. This allows corners in
the cumulative loss. We assume no recoil, delay, tides or other bodies.
-/

namespace StellarWind.Notebook
open OrbitLoss Wind Set Real Filter

/-! ## A unique orbit for each wind

The differential equations admit a unique solution on the whole
observation interval. This also covers a wind that stops and a
deadline much later than the initial period.
-/

theorem solve {T F : ℝ} {q : ℝ → ℝ} (ht : 0 ≤ T) (hf : 0 < F)
    (d : Capped T F id q) (e : q T < 1) :
    ∃ θ r p, Newton T θ q r p ∧ ∀ φ R P, Newton T φ q R P →
      EqOn θ φ (Icc 0 T) ∧ EqOn r R (Icc 0 T) ∧ EqOn p P (Icc 0 T) :=
  LongWind.well_posed ht hf.le d e.le

/-! ## A pair of bursts

A parameter triple $(d,a,b)$ gives the initial wait, the first loss
and the unused rate capacity in the gap. After waiting $d$, apply
rate $F$ for $a/F$, coast for $b/F$, apply rate $F$ for $(Q-a)/F$,
then coast to the deadline. The four formulas use time measured from
the end of the initial wait. They agree where intervals touch.
-/

theorem legs {F Q a b : ℝ} (hf : 0 < F) (ha : a ∈ Icc 0 Q) (hb : 0 ≤ b) (t : ℝ) :
    (t ≤ a/F → bursts F Q (a,b) t = F*t) ∧
    (t ∈ Icc (a/F) ((a+b)/F) → bursts F Q (a,b) t = a) ∧
    (t ∈ Icc ((a+b)/F) ((Q+b)/F) → bursts F Q (a,b) t = F*t-b) ∧
    ((Q+b)/F ≤ t → bursts F Q (a,b) t = Q) :=
  burst_legs hf ha hb t

/-! ## Exact matching through half a period

Fix the deadline $T\leq\pi$, cap $F$ and total loss $Q<1$.
Every allowed wind has exactly one cumulative history made of at most
two full-rate bursts with the same final radius, signed radial velocity
and swept angle. The tangential speed is fixed by the radius.

Uniqueness refers to the resulting function on $[0,T]$. Empty or
touching bursts can have several parameter descriptions. Other winds
may have those same final measurements.

The proof compares pairs of trajectories. With one history everywhere
above the other the angle is ordered. At equal angle one change in the
ordering of cumulative loss decides the radius. At equal angle and
radius two changes decide the signed radial velocity. Intermediate
values on compact sets of schedules then give the matching bursts.
-/

theorem compress {T F Q : ℝ} {q θ r p : ℝ → ℝ} (ht : T ∈ Icc 0 π) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ w ∈ parameters T F Q, ∀ other S U, Newton T other (pulse F Q w) S U →
        S T = r T → U T = p T → other T = θ T → EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) :=
  HalfOrbit.compress ht hf hq hc d e n

/-! ## The same total loss and a fixed gap

Observe at $T=\pi$ with cap one. Both examples lose three fifths of
the original mass. Lose $a$ first and $3/5-a$ last. Each active interval
uses the full rate. The gap lasts $\pi-3/5$ independently of the split.
-/

theorem schedule {a : ℝ} (ha : a ∈ Icc (0:ℝ) (3/5)) :
    Capped π 1 id (Reversal.wind a) ∧ Reversal.wind a π = 3/5 ∧
    (∀ t ∈ Icc 0 a, Reversal.wind a t = t) ∧
    (∀ t ∈ Icc a (π - (3/5-a)), Reversal.wind a t = a) ∧
    (∀ t ∈ Icc (π - (3/5-a)) π, Reversal.wind a t = t - (π - 3/5)) :=
  Reversal.schedule ha

/-! After the second pulse hold the remaining mass constant.
The resulting wind obeys the cap on every finite interval.
A single orbit solves the equations at every such deadline.
-/

theorem admissible {a : ℝ} (ha : a ∈ Icc (0:ℝ) (3/5)) :
    (∀ T, Capped T 1 id (Reversal.stopped a)) ∧
    (∀ t, π ≤ t → Reversal.stopped a t = 3/5) ∧
    ∃ θ r p, ∀ T : ℝ, 0 ≤ T → Newton T θ (Reversal.stopped a) r p :=
  ⟨Reversal.stopped_cap ha, fun _ ht => Reversal.stopped_after ha ht, Reversal.forever ha⟩

/-! ## Which planet escapes?

Twice the final specific energy is $p^2+1/r^2-2(1-Q)/r$.
Starting with $3/20$ and ending with $9/20$ makes this quantity
strictly negative. The proof bounds the angle reached before the
second burst and the work during it.
-/

theorem short_first {θ r p : ℝ → ℝ} (n : Newton π θ (Reversal.wind (3/20)) r p) :
    energy₂ (3/5) (r π) (p π) < 0 :=
  Reversal.short_first n

/-! Reverse the order. The first burst now removes $9/20$ of the
initial mass, and the final one removes $3/20$. The sign is positive.
Both signs follow by inequalities on the exact motion.
-/

theorem long_first {θ r p : ℝ → ℝ} (n : Newton π θ (Reversal.wind (9/20)) r p) :
    0 < energy₂ (3/5) (r π) (p π) :=
  Reversal.long_first n

/-! ## All future times

After mass loss stops, energy is constant. Negative energy bounds
the radius above. In the positive case, the derivative of $rp$ is
twice the energy plus $2/(5r)$. The product therefore grows at least
linearly, while the radial velocity stays bounded. Thus the radius
tends to infinity.

The comparisons concern two winds in this idealized model. They do
not determine what will happen in a particular stellar system.
-/

theorem reversal :
    (∃ θ r p, Newton π θ (Reversal.wind (3/20)) r p ∧ energy₂ (3/5) (r π) (p π) < 0) ∧
    (∃ θ r p, Newton π θ (Reversal.wind (9/20)) r p ∧ 0 < energy₂ (3/5) (r π) (p π)) ∧
    (∀ θ r p, (∀ T : ℝ, 0 ≤ T → Newton T θ (Reversal.stopped (3/20)) r p) →
      ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → r t ≤ R) ∧
    (∀ θ r p, (∀ T : ℝ, 0 ≤ T → Newton T θ (Reversal.stopped (9/20)) r p) →
      Tendsto r atTop atTop) :=
  ⟨Reversal.reversal.1, Reversal.reversal.2,
    fun _ _ _ n => Reversal.remains_bounded n, fun _ _ _ n => Reversal.escapes n⟩

end StellarWind.Notebook
