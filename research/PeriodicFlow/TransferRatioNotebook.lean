import PeriodicFlow.TransferFraction
import PeriodicFlow.LogExist

/-! # A forbidden interval for the transfer ratio

Imagine solving the same fluid problem at finer and finer resolutions.
Can the ratio of a particular signed transfer to viscous loss settle
at one half?

**No.** Smooth continuation forces the ratio to zero. If continuation
fails, the ratio eventually exceeds every fixed number below one.
The proof leaves open whether failure can occur.
-/

namespace PeriodicFlow.Notebooks
open Filter

/-! ## One fixed field and one fixed time

On the periodic box of side $2\pi$, take a smooth, real, mean-zero,
incompressible initial velocity with spectrum $Z$. Use viscosity one
and no external force. Fix $T>0$. At stage $n$ keep the modes with
$|k|\le 2^n$, projecting both the initial field and the equations.

We use exact solutions of these finite systems. In Lean, `LogCut`
records a Galerkin solution and `LogRegular Z T` means that the
physical flow extends smoothly past $T$.

### What gets counted? {fold}

Let $v_k$ denote the velocity coefficients of one such solution.
For each pair with $|q|>\sqrt n$ and $|k|-|q|>\sqrt n$, set
$$
 X_{kq}=-\mathrm{Re}\left(i(k\cdot v_{k-q})
   (\overline{v_k}\cdot v_q)\right).
$$
Sum the signed work of these pairs and compare it with integrated
palinstrophy over all retained modes,
$$
 F_n=\int_0^T\sum_{(q,k)}(|k|^2-|q|^2)X_{kq}\,dt,
 \qquad
 P_n=\int_0^T\sum_k |k|^4 |v_k|^2\,dt.
$$

Write $R_n=F_n/P_n$, setting $R_n=0$ if $P_n=0$. Reverse transfers
enter with a minus sign. There is no assumption that $R_n$ lies in
the unit interval. The gap $\sqrt n$ is additive in radius, while
$2^n$ is the cutoff.

## If continuation succeeds

For a smooth continuation the Fourier mass is bounded by some $B$
on the whole time interval at sufficiently fine resolutions.
Incompressibility gives $k\cdot v_{k-q}=q\cdot v_{k-q}$. Pairing
opposite directions then bounds $2\sqrt n\,|F_n|$ by $B P_n$.
Division at positive $P_n$ gives a bound tending to zero. At zero
palinstrophy the ratio already vanishes.
-/

variable {T : ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}

/-- The smooth branch, with a fixed field and all sufficiently fine cutoffs. -/
theorem ratio_decay (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) :
    Tendsto (transferFraction u T) atTop (nhds 0) :=
  transfer_fraction_regular cuts data ht reg

/-! ## If continuation fails

A lower bound on $P_n$ makes division legitimate for all sufficiently
large $n$. Meanwhile the signed enstrophy balance forces the forward
work to exceed the backward work plus $c P_n$, for any fixed $c<1$.

The proof below chooses the gap $\sqrt n$, subtracts the backward
work, and divides by the positive denominator. The cutoff at which
the inequality starts to hold may depend on $c$.
-/

/-- On the failure branch every fixed threshold less than one is eventually exceeded. -/
theorem ratio_rise (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, c < transferFraction u T n := by
  have drain := far_drain_obstruction cuts data ht fail 0
  have signed := reverse_obstruction cuts data ht fail (sub_pos.mpr hc) 1 0
  filter_upwards [drain,signed] with n pos estimate
  rw [zero_mul] at pos
  have work := estimate (Real.sqrt n) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by positivity),one_mul])
  rw [transferFraction,reverse_split (cuts n) ht.le]
  exact (lt_div_iff₀ pos).mpr (by linarith only [work])

/-! ## Why no intermediate limit can survive

Suppose $R_n\to c$ for $0<c<1$. If the solution continues, uniqueness
of the limit gives $c=0$. If it fails, choose the midpoint
$(1+c)/2$. Convergence puts the ratios below this midpoint eventually,
while failure puts them above it eventually. The two tails intersect.
-/

/-- This rules out one half and every other limit strictly between zero and one. -/
theorem ratio_no_middle (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) {c : ℝ} (pos : 0 < c) (low : c < 1) :
    ¬ Tendsto (transferFraction u T) atTop (nhds c) := by
  intro limit
  by_cases regular : LogRegular Z T
  · exact pos.ne (tendsto_nhds_unique (ratio_decay cuts data ht regular) limit)
  have below := limit.eventually (gt_mem_nhds (show c < (1+c)/2 by linarith))
  have above := ratio_rise cuts data ht regular (show (1+c)/2 < 1 by linarith)
  obtain ⟨_,small,large⟩ := (below.and above).exists
  exact lt_asymm small large

/-! ## A sparse test is enough

The ratio need not converge to be useful. Suppose arbitrarily large
indices have $R_n\le c$ at some fixed threshold $0<c<1$. Any tail
on which all ratios exceed $c$ would contain one of those indices.
That rules out failure.

Here `∃ᶠ n in atTop` means that every cutoff index has a witness
at or beyond it. Any finite list of computations falls short of
this quantifier.
-/

/-- Both directions hold for each fixed threshold in the open interval. -/
theorem ratio_sparse (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) {c : ℝ} (pos : 0 < c) (low : c < 1) :
    LogRegular Z T ↔ ∃ᶠ n in atTop, transferFraction u T n ≤ c := by
  constructor
  · intro regular
    have small := (ratio_decay cuts data ht regular).eventually (gt_mem_nhds pos)
    exact (small.mono fun _ h => h.le).frequently
  intro often
  by_contra fail
  have high := ratio_rise cuts data ht fail low
  obtain ⟨_,small,large⟩ := (often.and_eventually high).exists
  exact large.not_ge small

/-! ### Do the required finite solutions exist? {fold}

Yes. For each cutoff the kinetic energy identity controls the finite
evolution up to any prescribed finite horizon. Choose a solution for
each $2^n$ and specialize the threshold to one half.
-/

/-- A sequence of exact finite evolutions exists for every eligible starting field. -/
theorem ratio_test_exists {T : ℝ} {Z : Spectrum} (data : PhysicalData Z) (ht : 0 < T) :
    ∃ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) ∧
      (LogRegular Z T ↔ ∃ᶠ n in atTop, transferFraction u T n ≤ 1/2) := by
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  exact ⟨u,f,cuts,ratio_sparse cuts data ht (by norm_num) (by norm_num)⟩

/-! ## Scope and source

The failure branch supplies a lower bound. It gives no general upper
bound by one and does not prove that the ratio converges on that branch.

In the accompanying `PeriodicFlow` directory, `FarFlow.lean` specifies
the pair selection, `FarDrain.lean` bounds palinstrophy and
`ReverseEndpoint.lean` compares forward and backward work.
`TransferFraction.lean` proves decay in the smooth case.
`LogExist.lean` supplies the exact cutoffs.
-/

end PeriodicFlow.Notebooks
