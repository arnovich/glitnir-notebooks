import Switching.Schedule

/-! # How long must a system stay before it can switch?

A machine has two operating modes. Left alone in either one it always returns
to rest. Can switching between them make it run away?

Let $K\ge0$ be a push. In the first mode
$$
u'=Kv-u,\qquad v'=-v,
$$
and in the second mode the roles of $u$ and $v$ are exchanged. Each mode decays at rate
one, but while it decays one variable pushes the other. The two modes push in opposite
directions. A **schedule** lists how long each stay lasts. The modes alternate, and the
state is continuous at every switch.

`Leg` is one mode with pushed variable `a` and pushing variable `b`. `Motion` runs the
modes alternately. `size` is the squared distance $u^2+v^2$ from rest, measured a time `t`
after switch number `n`.
-/

namespace Switching.Notebook
open Real Set Filter Topology

/-- Each mode settles on its own, however strong the push. -/
theorem each_mode_settles {K : ℝ} {a b : ℝ → ℝ} (h : Leg K a b) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) :=
  h.settles

/-- Every schedule and every start have a motion. -/
theorem run (K : ℝ) (dwell : ℕ → ℝ) (u₀ v₀ : ℝ) :
    ∃ u v, Motion K dwell u v ∧ u 0 0 = u₀ ∧ v 0 0 = v₀ :=
  motion_exists K dwell u₀ v₀

/-! ## The worst single stay

The first mode has the exact solution $u=e^{-t}(u_0+Ktv_0)$ and $v=e^{-t}v_0$. So a stay of
length $t$ shears the plane by $s=Kt$ and then shrinks it by $e^{-t}$. For a shear by
$s=2\sinh\alpha$ the longest possible stretch is $e^{\alpha}$. The
gap $E$ between the square of this bound and the squared length is never negative:
$$
E=e^{2\alpha}(x^2+y^2)-(x+sy)^2-y^2, \qquad E=se^{-\alpha}(e^{\alpha}x-y)^2\ge0.
$$
One stay therefore multiplies the distance from rest by at most
$e^{\alpha(t)-t}$, where $\sinh\alpha(t)=Kt/2$. In Lean $\alpha(t)$ is `stretch K t`.
-/

/-- The bound on the squared distance after one stay. -/
theorem one_stay {K : ℝ} (hK : 0 ≤ K) {a b : ℝ → ℝ} (h : Leg K a b) {t : ℝ} (ht : 0 ≤ t) :
    a t ^ 2 + b t ^ 2 ≤ exp (2 * (stretch K t - t)) * (a 0 ^ 2 + b 0 ^ 2) :=
  h.bound hK ht

/-! ## A weak push is harmless

For $K\le2$ we have $Kt/2\le t\le\sinh t$, so $\alpha(t)\le t$ for every stay.
-/

/-- No schedule, however fast or irregular, moves the state further out than its start. -/
theorem weak_push {K : ℝ} {dwell : ℕ → ℝ} {u v : ℕ → ℝ → ℝ} (hK : 0 ≤ K) (hK2 : K ≤ 2)
    (hd : ∀ n, 0 ≤ dwell n) (h : Motion K dwell u v) :
    ∀ n, ∀ t ≥ 0, size u v n t ≤ size u v 0 0 :=
  Switching.weak_push hK hK2 hd h

/-! ## The exact minimum stay

For $K>2$ the line $Kt/2$ starts above $\sinh t$ and crosses it once, at a time $T$ with
$$
\sinh T=\frac{KT}{2}.
$$
Stays of at least $T$ never lengthen the state from one switch to the next. In between it
may be longer for a while.

Shorter stays can fail. Switch every $\tau<T$ and start at $(1,e^{\alpha(\tau)})$. After two
stays the state points the same way and is longer by the factor $e^{2(\alpha(\tau)-\tau)}>1$.
-/

/-- One time separates the safe schedules from the unsafe constant ones. -/
theorem minimum_stay {K : ℝ} (hK : 2 < K) : ∃ T > 0, sinh T = K * T / 2 ∧
    (∀ dwell u v, Motion K dwell u v → (∀ n, T ≤ dwell n) →
      ∀ n, size u v n 0 ≤ size u v 0 0) ∧
    ∀ τ, 0 < τ → τ < T → ∃ u v, Motion K (fun _ => τ) u v ∧
      Tendsto (fun n => size u v (2 * n) 0) atTop atTop :=
  exact_threshold hK

/-- With a push of 3 the minimum stay lies between 1.62 and 1.63. -/
theorem push_three : sinh 1.62 < 3 * 1.62 / 2 ∧ 3 * 1.63 / 2 < sinh 1.63 :=
  bracket_three

/-! ## How fast a safe schedule decays

If every stay lasts at least $\tau$, put
$$
r=1-\frac{\alpha(\tau)}{\tau}.
$$
Convexity of $\sinh$ gives $\alpha(t)\le t\,\alpha(\tau)/\tau$ for every longer stay. The
squared distance then decays at rate $2r$ in elapsed time, for every such schedule, with
one fixed factor for the growth between switches. The rate is positive when $\tau>T$.
-/

/-- A guaranteed decay rate, uniform over all schedules with stays of at least `τ`. -/
theorem decay {K τ : ℝ} {dwell : ℕ → ℝ} {u v : ℕ → ℝ → ℝ} (hK : 0 ≤ K) (hτ : 0 < τ)
    (hsafe : K * τ / 2 < sinh τ) (hd : ∀ n, τ ≤ dwell n) (h : Motion K dwell u v) :
    0 < rate K τ ∧ ∀ n, ∀ t ≥ 0, size u v n t ≤ exp (2 * stretch K τ) *
      (exp (-(2 * rate K τ * (elapsed dwell n + t))) * size u v 0 0) :=
  ⟨(rate_pos hτ).mpr hsafe, (slow_switching hK hτ hd h).2⟩

/-! ## Scope

The two modes here decay equally fast and push equally hard. The argument is short, and
sufficient conditions for this kind of pair were known: see
[Tripathi and Agarwal](https://arxiv.org/abs/2109.04201) on planar switched systems. We have
not found this exact threshold stated before.
-/

end Switching.Notebook
