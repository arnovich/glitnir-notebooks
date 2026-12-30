import PeriodicFlow.CrowdBarrier
import PeriodicFlow.CrowdLedger

/-! # How many outputs can one Fourier mode feed?

Suppose a single wave feeds seven shorter waves at the same instant.
We will count its energy seven times. Why should that tell us anything
about a fluid that loses energy as it moves?

The repeated count appears in an upper bound on the work that drives
small scales. We can allow each source a certain number of outputs for
free. **A bound on the accumulated cost of the rest, along arbitrarily
fine resolutions, is equivalent to smooth continuation.** We will see
what must survive even if we delete the strongest allowed transfers.
-/

namespace PeriodicFlow.Notebooks
open Filter MeasureTheory Set

/-! ## Choose the pairs

Fix a smooth, real, divergence-free initial velocity of mean zero on
the periodic cube of side $2\pi$. Write $Z$ for its Fourier coefficients
and $M=\sum_q |Z_q|$. Take unit viscosity and no external force. At
each cutoff $N=2^n$, solve the exact Fourier–Galerkin equations up to
$T>0$ with the same initial field projected onto $|k|\le N$. In Lean, `LogCut`
records one such solution. The proof `log_exists` supplies one for
every cutoff, even if the full flow fails to continue.

At one instant write $v_k$ for a velocity coefficient. For a transfer
from $q$ to $k$, the wave at $p=k-q$ transports the velocity. Put
$y=|q|$, $x=|k|$, $d=|p|$. With the inner product linear in its second
argument, the work in the enstrophy balance is
$$
 W_{kq}=-(x^2-y^2)\operatorname{Re}
 \big(i\langle k,v_p\rangle\langle v_k,v_q\rangle\big).
$$

Count $k$ as an **active output** of $q$ if $x>y$,
$W_{kq}>x|v_k|^2/32400$ and the carrier meets both bounds
$$
 \frac{y^4}{1200^2\cdot108(1+M^2)}<d^5,
 \qquad d^2<(1+60000M)y^3 .
$$
Let $m_q$ be the count. Two distinct outputs at the same radius
contribute two, even though their frequencies have equal length.

## Why the source weight repeats

Write $W$ for the sum of active work, $Y=\sum_k |k|^2|v_k|^2$ for
enstrophy and $P=\sum_k |k|^4|v_k|^2$ for palinstrophy. Then
$$
 W^2\le 4 P Y \sum_q |v_q|^2 m_q .
$$

Incompressibility bounds the size of one term by
$2x^2|v_k|\,d|v_p|\,|v_q|$. Split off the last factor in
Cauchy–Schwarz. For each fixed $k$, the labels $p=k-q$ are distinct
as $q$ varies, so their squared weighted coefficients sum to at most
$Y$. The other sum contains one copy of $|v_q|^2$ for every active $k$.

### What did the selection miss? {fold}

All omitted positive outward work together costs at most $P/400$.
Each of the three ways to fail a test on carrier length or work
contributes at most $P/1200$. Overlap only makes this bound looser.

In Lean, `fanAbs` sums absolute work. Every selected pair in both
sums below has positive work. The state `z` stores weighted coefficients
and `velocity frequency` recovers the velocity.
-/

/-- Bound active work using the count and account for every omitted positive pair. -/
theorem transfers_rate {n : ℕ} {z g : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (mt : t ∈ Icc (0:ℝ) T) :
    let V := velocity frequency (z t)
    (fanAbs (2^n) (crowdActive Z V) V)^2 ≤
      4 * residenceViscosity (2^n) z t * viscRate (2^n) z t *
        crowdLoad (2^n) (crowdActive Z V) V ∧
    fanAbs (2^n) (fun k q => crowdPositive V k q ∧ ¬ crowdActive Z V k q) V ≤
      (1/400) * residenceViscosity (2^n) z t := by
  intro V
  exact ⟨crowd_rate cut data mt _ (crowd_active_order Z V),
    crowd_omitted fan_absorb_rule cut data mt⟩

/-! ## Allow some outputs for free

Fix one coefficient $B\ge0$ for all sources, times and cutoffs. The
allowance depends on the source radius. Write $[r]_+=\max(0,r)$ and set
$$
 b_B(y)=B y^2\log(1+y^2),\qquad
 C_B(t)=\sum_q |v_q|^2[m_q-b_B(|q|)]_+ .
$$
If the allowance is three and a source feeds seven active outputs,
its contribution drops from seven copies of its energy to four.

Why this particular allowance? The signed transfer $F$ satisfies
$Y'=2(F-P)$ and $F\le W+P/400$. Keep some accumulated dissipation
in $U(t)=1+Y(t)+\tfrac14\int_0^t P(r)\,dr$. A tangent bound for the
logarithm in the allowance gives
$$
 \frac{d}{dt}\log(1+\log U)
 \le 4B\big(2+\log(1+16B)\big)Y + 4C_B .
$$
The energy identity gives $2\int_0^T Y\,dt\le M^2$. If continuation
fails, the accumulated palinstrophy forces the left side to have
unbounded integral as $n$ grows. Only the excess can supply that growth.
Conversely, on a smooth interval Fourier decay bounds the cost uniformly
at all sufficiently fine cutoffs.

Here `LogRegular Z T` means smooth continuation of the full equations
past $T$. The quantifier `∃ᶠ n in atTop` asks for a witness beyond every
index. One constant must work for all those witnesses.
-/

variable {T B : ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}

/-- Bounded cumulative excess on an unbounded sequence is necessary and sufficient. -/
theorem transfers_criterion (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (hb : 0 ≤ B) :
    LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..T, crowdCost Z (2^n) B (u n) t) ≤ C :=
  crowd_cost_iff fan_absorb_rule crowd_reserve_rule cuts data ht hb

/-! ## When counts alone suffice

If every source stays within its allowance throughout the interval,
each positive part vanishes. We can take the integral of zero as
our common bound on any unbounded sequence of such cutoffs.
-/

/-- The same allowance must cover every time and every retained source. -/
theorem transfers_within_allowance (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (hb : 0 ≤ B)
    (often : ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      crowdDegree (2^n) (crowdActive Z (velocity frequency (u n t))) q ≤
        B * (frequency q^2 * Real.log (1 + frequency q^2))) :
    LogRegular Z T := by
  apply (transfers_criterion cuts data ht hb).mpr
  refine ⟨∫ _t in (0:ℝ)..T, (0:ℝ),often.mono fun n cap => ?_⟩
  exact intervalIntegral.integral_mono_on ht.le (crowd_cost_int (cuts n) ht.le B)
    intervalIntegrable_const (fun t m => (crowd_excess_zero _ _ _ _ (cap t m)).le)

/-! ## Near a first failure

Suppose continuation past $T$ fails. Write $T_*$ for the first
obstruction. Choose $0<s<T_*$, an allowance coefficient $B\ge0$,
a frequency floor $H$ and a target $K\ge0$.

The library proves several bounds together at **every sufficiently
large cutoff**. The first two concern the cumulative cost. A third
measures signed work left above a viscous threshold after the best
allowed removal. The last locates an interval where high sources alone
supply large positive work. We unpack the cost and interval statements
below.
-/

/-- The same cutoff satisfies all four conclusions in CrowdBarrier. -/
theorem transfers_together (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (before : s < firstObstruction Z) (hb : 0 ≤ B)
    (H : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, CrowdBarrier Z u s B H K n :=
  crowd_first_barrier fan_absorb_rule crowd_pay_rule crowd_reserve_rule
    cuts data ht fail hs before hb H hk

/-! ### The cost over the whole final interval

The smooth prefix $[0,s]$ contributes a bounded amount. On
$[s,T_*]$ even the excess after the allowance beats any fixed
multiple of one plus the total viscous energy loss. With zero
allowance the lower bound is $\tfrac12\log n+K$. Since $N=2^n$,
the logarithm is applied to the cutoff exponent.
-/

/-- Extract both cumulative bounds at once, setting the frequency floor to zero. -/
theorem transfers_late_cost (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (before : s < firstObstruction Z) (hb : 0 ≤ B)
    {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      1/2 * Real.log (n:ℝ) + K < (∫ t in s..firstObstruction Z, crowdCost Z (2^n) 0 (u n) t) ∧
      K * (1 + viscLoss (2^n) (u n) (firstObstruction Z)) <
        (∫ t in s..firstObstruction Z, crowdCost Z (2^n) B (u n) t) := by
  filter_upwards [transfers_together cuts data ht fail hs before hb 0 hk] with n bounds
  exact ⟨bounds.1,bounds.2.1⟩

/-! ### What survives deletion?

At each instant first retain only active pairs whose sources satisfy
$|q|>H$ and $m_q>b_B(|q|)$. Next omit any selection of outward pairs
using at most $b_B(|q|)$ outputs per source. This includes deleting
the strongest ones. The omission changes only the sum we inspect.

The order of choices matters. For each sufficiently large cutoff there
is a single interval $[a,b]$ inside $(s,T_*)$ that works for **every**
allowed deletion at **every** time in that interval. Its length may
shrink as the cutoff grows.
-/

/-- After deletion the active work of high, over-limit sources exceeds 99% of palinstrophy. -/
theorem transfers_after_deletion (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (before : s < firstObstruction Z) (hb : 0 ≤ B) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, s < a ∧ a < b ∧ b < firstObstruction Z ∧
      ∀ t ∈ Icc a b, ∀ A : Fan, CrowdSparse (2^n) B A →
        let V := velocity frequency (u n t)
        99/100 * residenceViscosity (2^n) (u n) t <
          fanAbs (2^n) (fun k q => crowdDense (2^n) B H Z V k q ∧ ¬ A k q) V := by
  filter_upwards [transfers_together cuts data ht fail hs before hb H (K := 0) le_rfl]
    with n bounds
  exact bounds.2.2.2

/-! This compares two instantaneous rates. Reverse transfers can reduce
the signed total $F$ even when the remaining positive work exceeds
$0.99P$.

## Why the energy bound leaves a gap

Try a sequence of numbers. At stage $j$ take radius $R=2^j$,
source energy $1/R$, duration $1/R^2$ and $R^3$ outputs. The viscous
loss for that stage is $R^2(1/R)(1/R^2)=1/R$. It sums to two.
The excess cost for the same stage is
$$
 \left[1-B\frac{\log(1+R^2)}{R}\right]_+ \longrightarrow 1 .
$$
The accumulated excess therefore diverges for every fixed allowance.
-/

/-- A scalar example separates bounded viscous loss from bounded cumulative excess. -/
theorem transfers_scalar (B : ℝ) :
    (∀ n : ℕ, (∑ j ∈ Finset.range n, crowdLedgerDissipation j) ≤ 2) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, crowdLedgerExcess B j) atTop atTop :=
  crowd_ledger B

/-! These numbers specify no velocity field or Fourier phases. Whether
the equations can sustain enough repeated transfers for a singularity
remains open. A finite list of computations cannot resolve the
unbounded sequence required by the criterion.

## Follow the proofs

In `PeriodicFlow`, `CrowdRate.lean` gives the counting estimate and
`CrowdActive.lean` bounds the omitted work. `CrowdCharge.lean` and
`CrowdCost.lean` lead to the criterion. The simultaneous bounds in
`CrowdBarrier.lean` use the high-source argument in
`CrowdConcentration.lean`. The scalar example is in `CrowdLedger.lean`.
-/

end PeriodicFlow.Notebooks
