import MissingBit

/-! # Can one missing bit defeat every production schedule?

Consider two possible futures. Either demand stays at zero or it
jumps once at a real time $\tau\in[1,2]$ to $\alpha\in[0.9405,1.01]$.
The range includes every $\alpha=\rho q$ for $0.95\le q\le 1$ and
$0.99\le\rho\le1.01$, as proved by `amplitude`. Everything except
whether the jump occurs may be known in advance. Can one production
schedule keep the metabolite $M$ in $[0.8,1.2]$ throughout $[4,7]$?

The variables are substrate $S$, biomass $X$, enzyme $E$ and metabolite
$M$. Demand $\ell$ and production $v$ satisfy $0\le\ell\le1.01$
and $0\le v\le14.4$.
The four equations, in order, are
$$
\begin{aligned}
S'&=-gX, & X'&=(g-d)X,\\
E'&=v-(d_E+g)E, &
M'&=aE-(b+g)M-\frac{\ell M}{1+kM}.
\end{aligned}
$$
Here $g=r S(1-\theta E^n/(K^n+E^n))$. The parameter ranges and initial
box appear in `MissingBit.Model`. In particular $0\le k\le 1/20$
includes linear removal at $k=0$ and saturation at $k=1/K_L$ for
every $20\le K_L\le22$.

A run satisfies the integral equations on $[0,25]$ with $E\ge0$
for the real power and $1+kM\ne0$ for division. Schedules are
Lebesgue measurable up to a null set and obey the bounds pointwise.
`well_posed` constructs a unique run for each admissible schedule and
for the feedback below. Success plays no part in existence.
-/

namespace MissingBit.Notebook
open Set

/-! ## Supply cancels

Write $M_0$ for the unloaded metabolite and $M_1$ for the loaded one.
With a common schedule, the first three variables solve the same
initial value problem. The proof of `common_upstream` projects the
integral equations and uses uniqueness. As a result $aE$ cancels
in the balance for $D=M_0-M_1$.
-/

/-- On the observation interval, only removal and a multiple of the gap remain. -/
theorem cancellation (p : Plant) (α v : ℝ) (x y : State) (hs : x 0 = y 0) (he : x 2 = y 2) :
    field p 0 v x 3 - field p α v y 3 =
      removal p α (y 3) - (p.b + growth p y) * (x 3 - y 3) :=
  gap_identity p α v x y hs he

/-! ## How fast must the gap grow?

Within the band the step removes at least
$\alpha\,(0.8)/(1+0.8/20)\ge1881/2600$.
The opposing term $(b+g)D$ is at most $(1.01+0.052)\,0.4$.
Integrating the difference over three time units would require
more change than the whole interval $[-0.4,0.4]$ allows.
-/

/-- The strict excess over the available change is 6239/65000. -/
theorem gap_budget :
    (1881 / 2600 - (101 / 100 + 13 / 250) * (2 / 5) : ℝ) = 19413 / 65000 ∧
    (7 - 4) * (19413 / 65000 : ℝ) = 58239 / 65000 ∧
    (58239 / 65000 : ℝ) - 4 / 5 = 6239 / 65000 := by
  norm_num

/-! ## Feedback from a single coordinate

Use a continuous rule that produces at $14.4$ for $M\le0.96$ and
at $8.2$ for $M\ge1.04$, with linear interpolation in between.
The enzyme lags behind the production input. To account for this,
track $R=M+0.19E$. The enzyme stays in $[0.98,20/11]$.

Rates here are integrands in the balances, so derivative inequalities
are understood almost everywhere. Initially $0.78\le R\le1.595$.
Below $R=63/55$ the controller gives maximum production and
$R'\ge 2.44-2.072R$. Two lower bounds suffice. Up to $R=1.02$
the rate is at least $0.25$, then it is at least $0.065$ up to
$63/55$. Above $R=1.3862$ the rate is at most $-0.07$.
Integrating these inequalities puts $R$ in the required interval
by time 3. See `MissingBit.Regulation` for the comparisons.
-/

/-- The weighted bounds leave exactly the required room for the enzyme. -/
theorem back_to_metabolite (m e : ℝ) (he : e ∈ Icc (49 / 50) (20 / 11))
    (hr : m + 19 / 100 * e ∈ Icc (63 / 55) (6931 / 5000)) : m ∈ Icc (4 / 5) (6 / 5) :=
  ⟨by linarith [hr.1, he.2], by linarith [hr.2, he.1]⟩

/-! ## The quantifiers make the difference

The theorem `feedback_and_replay` in `MissingBit.Solutions` covers
every measurable demand in $[0,1.01]$. Here we apply it to the two
histories. The rule reads only the current value of $M$, measured
exactly. For a known plant, initial state and disclosed history,
record the feedback output along that run and use the resulting
time function as a schedule. The replay agrees in every coordinate.

The final clause covers every schedule used unchanged in both
histories. Each has a unique run, and at least one of the two runs
violates the band somewhere in the closed interval $[4,7]$.
-/

/-- A single feedback works, each disclosed case admits replay, and every common schedule fails. -/
theorem one_missing_bit (p : Plant) (x₀ : State) (hi : Initial x₀)
    (α τ : ℝ) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hτ : τ ∈ Icc 1 2) :
    Policy regulator ∧
    (∀ t < τ, load α τ false t = load α τ true t) ∧
    (∀ bit, Demand (load α τ bit) ∧
      ∃ x, Run p (load α τ bit) regulator x₀ x ∧ Band x 3 25 ∧
        (∀ y, Run p (load α τ bit) regulator x₀ y → EqOn x y horizon) ∧
        ∃ v, Schedule v ∧ Run p (load α τ bit) (fixed v) x₀ x ∧
          ∀ y, Run p (load α τ bit) (fixed v) x₀ y → EqOn x y horizon) ∧
    (∀ v, Schedule v →
      (∀ bit, ∃ x, Run p (load α τ bit) (fixed v) x₀ x ∧
        ∀ y, Run p (load α τ bit) (fixed v) x₀ y → EqOn x y horizon) ∧
      ∀ x y, Run p (load α τ false) (fixed v) x₀ x →
        Run p (load α τ true) (fixed v) x₀ y →
        ∃ t ∈ Icc (4 : ℝ) 7, x t 3 ∉ Icc (4 / 5) (6 / 5) ∨ y t 3 ∉ Icc (4 / 5) (6 / 5)) := by
  have hd := demand_load ha τ
  refine ⟨regulator_policy, same_past _ _, fun bit => ⟨hd bit, feedback_and_replay p (hd bit) hi⟩,
    fun v hv => ⟨fun bit => well_posed p (hd bit) hv.policy hi, ?_⟩⟩
  exact fun _ _ => incompatible p hi ha hτ hv

end MissingBit.Notebook
