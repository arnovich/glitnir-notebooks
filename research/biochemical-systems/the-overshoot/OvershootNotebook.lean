import Rebound.Statements

/-! # Can feedback make up a shortage without overshooting?

A feedback loop holds the free amount of a molecule at a target. New binding sites appear
and take some of it up. The loop makes more until the free amount is back. Can it be tuned
so that the amount only climbs back to the target and never passes it?

A precursor $x$ makes the output $y$. The sites hold an amount $c$ and take up output at
the net rate $w$. Two controller species $z_1$ and $z_2$ remove each other in pairs.
$$
x'=F(z_1,z_2)-\gamma x, \qquad y'=x-\delta y-w, \qquad c'=w,
$$
$$
z_1'=\mu-\eta z_1z_2, \qquad z_2'=\theta y-\eta z_1z_2.
$$
There are $L$ sites, with $w=\beta y(L-c)-\rho c$. All rates are positive. The feedback
law $F$ sets the production.

Subtract the last two equations to see what the loop remembers:
$$
(z_2-z_1)'=\theta(y-y^*),\qquad y^*=\mu/\theta.
$$
So $z_2-z_1$ stores the running error, and the **target** $y^*$ is the only output at which the
loop can rest. We start at rest and add $L$ empty sites at time zero.

In Lean, `Rest` describes the resting controller levels, `Loaded` the motion after the sites
appear, and `Physical` says that no amount is negative and no more sites are
occupied than exist.
-/

namespace Rebound.Notebook
open Set MeasureTheory

variable {r : Rates} {s : Sites} {a b k α κ : ℝ} {x y c z₁ z₂ : ℝ → ℝ}

/-- With production $F=kz_1$ and any positive rates, the motion exists for all later times,
is physical and is the only one. -/
theorem motion (hk : 0 < k) (rest : Rest r (gain k) a b) (s : Sites) :
    ∃ x y c z₁ z₂, Loaded r (gain k) s a b x y c z₁ z₂ ∧ Physical s x y c z₁ z₂ ∧
      ∀ x' y' c' z₁' z₂', Loaded r (gain k) s a b x' y' c' z₁' z₂' → ∀ t ≥ 0,
        x' t = x t ∧ y' t = y t ∧ c' t = c t ∧ z₁' t = z₁ t ∧ z₂' t = z₂ t := by
  obtain ⟨x, y, c, z₁, z₂, h, p⟩ := loaded_exists (gain_regular hk) rest s
  exact ⟨x, y, c, z₁, z₂, h, p, fun _ _ _ _ _ h' => gain_unique h' h⟩

/-! ## Every tuning overshoots

Suppose the output never passed the target. It does fall below it, so the stored error
$z_2-z_1$ drops and can never come back. This leaves $z_1$ above its resting level for good,
and $z_2$ below. Production then stays above what the target needs by a fixed amount.

The extra output has to go somewhere. Loss takes no more than it does at the target, and
binding only moves output to the sites. So the sum $y+c$ keeps growing:
$$
(y+c)'=x-\delta y\ge x-\delta y^*>0.
$$
But $y$ is at most $y^*$ and $c$ is at most $L$. This is a contradiction.
-/

/-- **No tuning avoids it.** The output falls below target, and at some time it is above. -/
theorem overshoots (hk : 0 < k) (rest : Rest r (gain k) a b)
    (h : Loaded r (gain k) s a b x y c z₁ z₂) :
    (∃ t ≥ 0, y t < r.target) ∧ ∃ t ≥ 0, r.target < y t :=
  plain_overshoots hk rest h

/-- The binding sites are only an example. Let anything remove output at a rate $w$ whose
running total $c$ stays bounded above. If the output is ever below target, it is above target at some
time. Here $F$ is any law that rises when $z_1$ rises and $z_2$ falls. -/
theorem any_demand {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (law : Law F)
    (rest : Rest r F (z₁ 0) (z₂ 0)) (h : Loop r F x y c w z₁ z₂) (pos : ∀ t ≥ 0, 0 ≤ z₂ t)
    {B : ℝ} (bounded : ∀ t ≥ 0, c t ≤ B) (dip : ∃ t ≥ 0, y t < r.target) :
    ∃ t ≥ 0, r.target < y t :=
  let ⟨_, ht, low⟩ := dip
  h.overshoot law rest pos bounded ht low

/-- **A limit on production does not help.** The law $F=\alpha\kappa/(\kappa+z_2)$ never makes
more than $\alpha$. If that is enough to hold the target, the loop has a resting state, the
motion exists and every such motion overshoots. -/
theorem limited (r : Rates) (s : Sites) (hκ : 0 < κ) (hα : r.γ * (r.δ * r.target) < α) :
    ∃ a b, Rest r (saturating α κ) a b ∧
      (∃ x y c z₁ z₂, Loaded r (saturating α κ) s a b x y c z₁ z₂ ∧ ∀ t ≥ 0, κ + z₂ t ≠ 0) ∧
      ∀ x y c z₁ z₂, Loaded r (saturating α κ) s a b x y c z₁ z₂ → (∀ t ≥ 0, κ + z₂ t ≠ 0) →
        (∃ t ≥ 0, y t < r.target) ∧ ∃ t ≥ 0, r.target < y t :=
  saturating_overshoots r s hκ hα

/-! ## The excess catches up with the shortage

For $F=kz_1$ there is more. On a plot of output against time, compare the area between the
curve and the target where output is below with the area where it is above. The change in the
stored error is $\theta$ times the area above minus the area below. If it stayed negative by a fixed
amount, output would pile up as before. This argument does not assume that the loop settles.
-/

/-- At arbitrarily late times the area above target is at least the area below it, less any
chosen $\varepsilon>0$. -/
theorem catches_up (hk : 0 < k) (rest : Rest r (gain k) a b)
    (h : Loaded r (gain k) s a b x y c z₁ z₂) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t ≥ T, (∫ u in (0 : ℝ)..t, max (r.target - y u) 0) - ε ≤
      ∫ u in (0 : ℝ)..t, max (y u - r.target) 0 :=
  excess_catches_up hk rest h hε T

/-! ## A constant supply does not overshoot

Now switch the feedback off and hold production at its resting value. The output falls in
the same way, and recovers as the sites fill up. At the target the sites hold
$$
H=\frac{\beta y^*L}{\beta y^*+\rho}.
$$
Output above $y^*$ could only come from sites holding more than $H$, and sites could hold
more than $H$ only if output were above $y^*$. Neither happens first. The total shortage is
also limited, since the only output that is missing is what the sites took.
-/

/-- Without feedback the output never passes the target, and the area below it is at most
$H/\delta$. -/
theorem constant_supply (rest : Rest r (fun _ _ => r.γ * (r.δ * r.target)) a b)
    (h : Loaded r (fun _ _ => r.γ * (r.δ * r.target)) s a b x y c z₁ z₂) : ∀ t ≥ 0,
      y t ≤ r.target ∧ ∫ u in (0 : ℝ)..t, (r.target - y u) ≤ s.held r / r.δ :=
  Rebound.constant_supply rest h

/-! ## Scope

The loop starts at rest, and its controller species are lost only through each other. The
proofs give neither the height of the overshoot nor its time. They do not say that the loop
settles, and in simulations with a high gain it keeps oscillating. The area comparison is
proved only for laws that depend on $z_1$ alone. A constant supply holds the target only as
long as no rate changes, which is why a cell would use feedback at all.

The controller is due to [Briat, Gupta and Khammash](https://arxiv.org/abs/1410.6064). In linear control
it is well known that a loop that stores the error and settles must overshoot.
[Cappelletti, Gupta and Khammash](https://arxiv.org/abs/1910.05531) study the long-run behavior of
related nonlinear networks under disturbances. We have not found an earlier proof that every
tuning of this loop overshoots from rest without assuming that it settles.
-/

end Rebound.Notebook
