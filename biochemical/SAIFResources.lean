import SAIF

/-! # What if the load arrives at any time?

A feedback loop runs for 100 model time units. At any real time
$0 \le \tau \le 100$, new binding sites become available. All five
variables start at zero and carry over continuously at the change.
Can we bound the total inputs without knowing the switch time?

In order, the coordinates are $x,y,z_1,z_2,c$. The precursor $x$
supplies unbound output $y$. The controller variables are $z_1,z_2$,
and $c$ is the amount bound. Write $L=0$ before the switch and $L=2$
afterwards. With $u=3.16129\,\kappa/(\kappa+z_2)$, $\kappa=0.147261$
and $b=y(L-c)-c$, the equations are
$$
\begin{aligned}
x'&=u-x, & y'&=x-y-b, & c'&=b-c/5,\\
z_1'&=2-8z_1z_2-0.03z_1, &
z_2'&=y-8z_1z_2-0.03z_2.
\end{aligned}
$$
Each phase uses derivatives within its own interval. At an interior
switch these are the two one-sided derivatives. At either endpoint
only the phase of positive length determines a slope.
-/

namespace SAIF.Notebook
open Set

/-! ## Binding disappears from the sum

Whenever binding takes one unit out of $y$, it adds one to $c$.
The bound material also leaves at rate $c/5$. Hence $q=y+c$ obeys
$q'=x-q+0.8c$ in both phases.
-/

/-- The binding term cancels, including at the switch on each side. -/
theorem output_balance (p : State) (L : ℝ) :
    field L p 1 + field L p 4 = p 0 - (p 1 + p 4) + 4 / 5 * p 4 := by
  simp [field]
  ring

/-! ## A second cancellation

Let $d=z_2-z_1$. The controller loss $8z_1z_2$ cancels in $d'$.
Adding $x$, $q$ and $d$ cancels $y$ as well. Call the result $H$.
-/

/-- The rate of H has no explicit dependence on the binding capacity. -/
theorem combined_balance (p : State) (L : ℝ) :
    field L p 0 + (field L p 1 + field L p 4) + (field L p 3 - field L p 2) =
      control p - 2 - p 4 / 5 - 3 / 100 * (p 3 - p 2) := by
  simp [field]
  ring

/-! ## Why H stays below 7.8

The physical box gives $x\le 3.2$ and $0\le c\le 2$. The equation
for $q$ gives $q\le 4.8$. Above $c=1.5$ we would have $y\le 3.3$
and $L-c\le 0.5$, so $c'\le 3.3(0.5)-1.2(1.5)<0$.
This improves the bounds to $c\le 1.5$ and $q\le 4.4$.

If $H>7.8$, then $z_2\ge d>0.2$, forcing $u<2$ and $H'<0$.
The proof in `SAIF.Bounds` applies this argument on both phases.
-/

/-- The sign change follows directly from the feedback law. -/
theorem reduced_supply (p : State) (h : 1 / 5 ≤ p 3) : control p < 2 := by
  apply (div_lt_iff₀ (show 0 < kappa + p 3 by linarith [kappa_pos])).mpr
  unfold alpha kappa
  linarith

/-! ## Integrating the budgets

Since $d\le H\le 7.8$ and $c\le 1.5$, the combined balance gives
$u\le H'+2.534$. The starting value is zero. Integrating across
the switch gives a bound of $7.8+100(2.534)=261.2$.

For controller synthesis, set $W=d-0.03q$. The next identity places
$1.06y$ in its rate. Since $W\le H$, integrating it gives
$1.06\int_0^{100}(2+y)\,dt\le 7.8+435.4=443.2$.
Thus 420 suffices.
-/

/-- The extra term from the bound pool is nonnegative. -/
theorem synthesis_balance (p : State) (L : ℝ) :
    field L p 3 - field L p 2 - 3 / 100 * (field L p 1 + field L p 4) =
      53 / 50 * p 1 - 2 - 3 / 100 * (p 0 + (p 1 + p 4) + (p 3 - p 2)) +
        9 / 250 * p 4 := by
  simp [field]
  ring

/-! ## Can the output cross 2.6?

Write $q=y+c$ again. Before the switch, $c=0$ and the proof gives
$x+3q\le 10.4$. Thus $y'\le 10.4-4y$.

After the switch, a different estimate $x+3.6q\le17.16$ gives
$$
y'=x-3y+yc+c\le (6.6-c)(2.6-y).
$$
Since $c\le 1.5$, the derivative is negative whenever $y>2.6$.
The module `SAIF.Peak` obtains the two estimates by successively
bounding $x+m q$ for increasing $m$.
-/

/-- Together with the occupancy bound, this prevents a crossing above 2.6. -/
theorem loaded_rate (p : State) (h : p 0 + 18 / 5 * (p 1 + p 4) ≤ 429 / 25) :
    field 2 p 1 ≤ (33 / 5 - p 4) * (13 / 5 - p 1) := by
  change p 0 - p 1 - (p 1 * (2 - p 4) - p 4) ≤ _
  linarith

/-! ## The result for every real switch time

The proof constructs a physical solution, then proves the bounds on that
same solution. The two budgets count integrated rates in the equations.
They impose no recovery deadline.
-/

/-- From zero initial data, both cumulative budgets hold for the unique physical run. -/
theorem any_switch (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 100) :
    ∃ X : ℝ → State, Run τ X ∧
      (∀ t ∈ Icc (0 : ℝ) 100, ∀ i, 0 ≤ X t i) ∧
      (∀ t ∈ Icc (0 : ℝ) 100, X t 1 ≤ 13 / 5) ∧
      (∀ t ∈ Icc (0 : ℝ) 100, X t 2 + X t 3 ≤ 8) ∧
      (∀ t ∈ Icc (0 : ℝ) 100, control (X t) ≤ 4) ∧
      (∫ t in (0 : ℝ)..100, control (X t)) ≤ 1306 / 5 ∧
      (∫ t in (0 : ℝ)..100, (2 + X t 1)) ≤ 420 ∧
      (∀ Y, Run τ Y → (∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + Y t 3) →
        EqOn X Y (Icc 0 100)) := by
  obtain ⟨X, h⟩ := resources_at τ hτ
  have bound := peak hτ h.run h.before h.after h.material h.controller
  exact ⟨X, h.run, h.nonnegative, bound, fun t ht => (h.controller t ht).2, h.supply,
    h.actuation, h.synthesis, h.unique⟩

end SAIF.Notebook
