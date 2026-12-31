import Budget.Inflow

/-! # What phospholipid production reveals about acyl supply

Five micromolar free palmitoyl-CoA can mean two different things.
The concentration might be held fixed as molecules bind. Or the
initial pool might be allowed to run down. How much phospholipid
can each model make? And how much new donor would the second model
need to approach the first?

We use the deterministic equations of van den Berg et al.
([FEBS Letters, 2025, Tables S1 and S2](https://doi.org/10.1002/1873-3468.15092))
as reconstructed from [Bokinsky and van den Berg, Figshare v1](https://doi.org/10.6084/m9.figshare.27302661.v1).
The published model deliberately fixes the abundant donor. We change
the equations at the donor switch, setting the ACC_FabD rate to zero
in both comparisons. This stops new malonyl-ACP formation through
that channel. Existing intermediates can still react. Depletion and
replenishment below are further mathematical alternatives.

## A common start

Time is in seconds and concentrations are in µM. The original 69
dynamic concentrations evolve from the specified initial state for
8,000 seconds with free 16-CoA at zero. The post-switch clock starts
at zero there. `Change 0 pre z` includes that entire history and a
600-second continuation with 16-CoA held at 5. The first argument
of `Change` multiplies ACC_FabD after the switch. The deposited
version uses 1.

A second continuation starts at the same `pre 8000`. It opens with
$D$ of free donor and receives cumulative additions $B(t)$.
`InputPlan B T` means $T\ge0$, $B(0)=0$ and $B$ is nondecreasing
on $[0,T]$. This includes integrals of nonnegative integrable rates
and jumps. The physical free concentration $d(t)$ can jump.
We solve for the continuous coordinate $d(t)-B(t)$ together with
the 69 original concentrations. `free B y` adds $B$ back and
`pools y` selects those 69 concentrations.

The following existence and uniqueness result keeps the comparison
from depending on a hypothetical state at the switch. Uniqueness
is on the specified windows and for a given input.
-/

namespace Palmitate.Notebook

open Bridge Budget Turnover Set
open Bridge.Reserve (Y)

/-- Both continuations exist. Every solution agrees with them on its window. -/
theorem solutions (B : ℝ → ℝ) (D T : ℝ) (hb : InputPlan B T) (hd : 0 ≤ D) :
    ∃ pre z y, Change 0 pre z ∧ Budget.Run B D (pre 8000) T y ∧
      (∀ p v, Change 0 p v → EqOn pre p (Icc 0 8000) ∧ EqOn z v (Icc 0 600)) ∧
      (∀ u, Budget.Run B D (pre 8000) T u → EqOn y u (Icc 0 T)) := by
  obtain ⟨pre,z,y,h,k,unique⟩ := realized hb hd (le_refl 0)
  exact ⟨pre,z,y,h,k,fun _ _ h' => h.unique h',unique⟩

/-! ## Which output?

Let $W$ be the phospholipid (PL) concentration. Gross production
$J$ sums the 16 conversions of phosphatidic acid (PA) to PL.
The model quantity labelled “PL flux” sums the removal rates.
Dividing by the fixed one-litre volume gives $\lambda W$. Thus
$W'=J-\lambda W$. The output `produced` integrates $J$ alone.
-/

/-- The stock balance separates gross production from growth dilution. -/
theorem stock_balance (pre z : ℝ → X) (h : Change 0 pre z)
    (t : ℝ) (ht : t ∈ Icc 0 600) :
    HasDerivWithinAt (fun s => stock (z s))
      (gross (z t) - growth * stock (z t)) (Icc 0 600) t := by
  exact h.balance.dW t ht

/-! ## Fixed concentration versus a finite pool

Write $G$ for `produced z 600`. We bound this actual reference
output from below. We also bound the net binding of 16-CoA from
the fixed pool. The last integral counts association minus
dissociation at PlsB and PlsC. Maintaining a concentration of 5
allows more than 312 times that amount to leave the free pool.
-/

/-- The reference has large cumulative output with ACC_FabD off. -/
theorem fixed_output (pre z : ℝ → X) (h : Change 0 pre z) :
    796.69 ≤ produced z 600 ∧
    1560 < ∫ s in (0 : ℝ)..600, net16 5 (z s) := by
  refine ⟨h.production.1, ?_⟩
  linarith only [post_net16 h.before h.initial h.after h.event h.event_bound.le]

/-! Now let `Reserve 0 T d x` track a free pool that loses donor
on binding and recovers it on dissociation, with no additions.
The alternative may run for any finite duration $T$. Comparing
the two separate bounds $796.69$ and $764.500005$ would yield a
gap of only about 32. The stronger comparison uses the *same*
initial PA in both calculations. PA that helps the finite pool
also helps the fixed reference.
-/

/-- Even with more time, a 5 µM reserve falls over 400 µM short. -/
theorem finite_gap (pre z x : ℝ → X) (d : ℝ → ℝ) (T : ℝ)
    (h : Change 0 pre z) (k : Reserve 0 T d x)
    (ht : 0 ≤ T) (hd : d 0 = 5) (hx : x 0 = pre 8000) :
    produced x T ≤ 764.500005 ∧ produced x T + 400 < produced z 600 ∧
    produced x T < 0.6551 * produced z 600 := by
  have pos : 0 < produced z 600 := by linarith only [h.production.1]
  exact ⟨k.finite_ceiling h.before h.initial hx hd (right_mem_Icc.mpr ht),
    (k.contrast h.before h.initial hx hd ht h.after le_rfl h.event).1,
    (div_lt_iff₀ pos).mp (SupplyReader.share h k hd hx ht).2⟩

/-- Zero additions recover the depleting donor and all original pools. -/
theorem no_additions (pre z : ℝ → X) (h : Change 0 pre z) (T : ℝ) (ht : 0 ≤ T) :
    ∃ y d x, Budget.Run (fun _ => 0) 5 (pre 8000) T y ∧
      Reserve 0 T d x ∧ d 0 = 5 ∧ x 0 = pre 8000 ∧
      EqOn (free (fun _ => 0) y) d (Icc 0 T) ∧ EqOn (pools y) x (Icc 0 T) := by
  have hp := (h.before 8000 (by norm_num)).1
  obtain ⟨y,k⟩ := (zero_plan ht).exists_run (by norm_num : (0 : ℝ) ≤ 5) hp
  obtain ⟨d,x,hd,hx,r⟩ := reserve_exists (le_refl 0) (by norm_num : (0 : ℝ) ≤ 5) hp ht
  refine ⟨y,d,x,k,r,hd,hx,?_⟩
  have he : free (fun _ => 0) y = fun s => y s none := by ext; simp [free]
  rw [he]
  exact k.matches_reserve r hd hx

/-! ## What replenishment must pay for

With additions, cumulative net use is $Z(t)=D+B(t)-d(t)$.
It counts chains that have left the free pool, including those
still bound to enzymes. The donor balance holds even at jumps.
The same increment is counted in both $B$ and $d$.
-/

/-- The integrated binding rate accounts exactly for the free donor. -/
theorem net_binding (B : ℝ → ℝ) (D T t : ℝ) (x : X) (y : ℝ → Y)
    (k : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, net16 (free B y s) (pools y s)) =
      D + B t - free B y t := by
  exact k.net_integral ht

/-! Count one chain in each lysophosphatidic acid (LPA) molecule
and two in each PA molecule. At the switch let the respective
concentrations be $L$ and $P$. The pre-switch dynamics give
$L+P\le737$. The remaining carrier inventory contributes at most
$50.00001$ chain equivalents. For output $F$ of the alternative,
$$
  2F\le50.00001+L+2P+Z(T).
$$
We can also credit both precursor pools to the fixed reference.
`Credit.reference` interpolates three lower curves for production
over the triangle $L,P\ge0$, $L+P\le737$. At 600 seconds this gives
$$
  G\ge760+\frac{104}{737}L+\frac{415.52}{737}P
   \ge438.52+L/2+P.
$$
This avoids giving the alternative the largest possible starting
inventory while treating the reference as if it started empty.
-/

/-- The same precursor allowance enters both bounds. -/
theorem shared_precursors (pre z : ℝ → X) (h : Change 0 pre z) :
    Budget.waiting (pre 8000) ≤ 1474 ∧
    877.04 + Budget.waiting (pre 8000) ≤ 2 * produced z 600 := by
  have ht : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have hl := State.L_nonneg _ (h.before.feasible h.initial ht).physical
  have hp : (warm (pre 8000)).L + (warm (pre 8000)).P ≤ 737 :=
    h.before.precursor_bound h.initial ht
  unfold Budget.waiting
  constructor <;> linarith only [hl,hp,Credit.reference h]

/-! ## Eliminate the unknown switch state

If $F\ge\eta G$ with $0\le\eta\le1$, put $A=L+2P$. Then
$$
 Z(T)\ge877.04\eta-50.00001-(1-\eta)A
       \ge2351.04\eta-1524.00001.
$$
The second step uses $A\le1474$. The net use is also nonnegative
because the relevant enzyme complexes start empty at the switch.
-/

/-- A necessary amount for every target fraction, regardless of timing. -/
theorem required_use (pre z : ℝ → X) (B : ℝ → ℝ) (D T η : ℝ) (y : ℝ → Y)
    (h : Change 0 pre z) (k : Budget.Run B D (pre 8000) T y)
    (lo : 0 ≤ η) (hi : η ≤ 1) (target : η * produced z 600 ≤ produced (pools y) T) :
    max 0 (2351.04 * η - 1524.00001) ≤ D + B T - free B y T := by
  obtain ⟨cap,credit⟩ := shared_precursors pre z h
  have cost : 2 * produced (pools y) T ≤
      50.00001 + Budget.waiting (pre 8000) + (D + B T - free B y T) := by
    simpa only [Budget.waiting,add_assoc] using k.cost h
  exact max_le (k.net_nonneg h) (by
    linarith only [target,cost,mul_le_mul_of_nonneg_left credit lo,
      mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hi)])

/-! The target is a fraction of $G$ itself. Replacing $G$ by
its floor of 796.69 would change the question. Starting with
5 µM already in the pool reduces the necessary additions by 5.
Every unit left free at the end must be added back.
-/

/-- Ninety percent requires 591.93599 µM of net use over any finite horizon. -/
theorem ninety_percent (pre z : ℝ → X) (B : ℝ → ℝ) (T : ℝ) (y : ℝ → Y)
    (h : Change 0 pre z) (k : Budget.Run B 5 (pre 8000) T y)
    (target : 0.9 * produced z 600 ≤ produced (pools y) T) :
    591.93599 ≤ 5 + B T - free B y T ∧ 586.93599 + free B y T ≤ B T := by
  have use := required_use pre z B 5 T 0.9 y h k (by norm_num) (by norm_num) target
  have lower := (le_max_right _ _).trans use
  constructor <;> linarith only [lower]

/-- Matching the full reference requires 827.03999 µM of net use. -/
theorem parity (pre z : ℝ → X) (B : ℝ → ℝ) (T : ℝ) (y : ℝ → Y)
    (h : Change 0 pre z) (k : Budget.Run B 5 (pre 8000) T y)
    (target : produced z 600 ≤ produced (pools y) T) :
    827.03999 ≤ 5 + B T - free B y T ∧ 822.03999 + free B y T ≤ B T := by
  have use := required_use pre z B 5 T 1 y h k zero_le_one le_rfl (by simpa using target)
  have lower := (le_max_right _ _).trans use
  constructor <;> linarith only [lower]

/-! ## Why the timing matters

Now require 90% by $T=600$. The total transfer rate at PlsB and
PlsC is at most 20.6 µM of chains per second. Transfers increase
$L+2P$, and each PA conversion reduces it by two while increasing
$F$ by one. So $L+2P+2F$ can grow by at most $20.6(600-t)$ after
time $t$. The inventory bound through time $t$ is
$$
  2F(t)+A(t)\le50.00001+A(0)+Z(t),\qquad A(t)=L(t)+2P(t).
$$
Adding the remaining transfer allowance and dropping the
nonnegative terminal inventory $A(600)$ gives
$$
  2F(600)\le50.00001+A(0)+Z(t)+20.6(600-t).
$$
This bounds the contribution of later transfers even though net
binding itself can include donor still waiting on an enzyme.

At $t=575$ the most generous remaining allowance is $515$.
Subtract it and the opening 5 from $591.93599$. At least
$71.93599$ of additions plus the free remainder is needed by then.
We evaluate both $B$ and $d$ at 575 itself. For `stepAt` a jump
at that instant counts on arrival. It increases both $B(575)$ and
$d(575)$ equally and so cannot improve the net-use inequality
at that instant.
-/

/-- A necessary earlier amount, even if later supply has no common upper bound. -/
theorem by_second_575 (pre z : ℝ → X) (B : ℝ → ℝ) (y : ℝ → Y)
    (h : Change 0 pre z) (k : Budget.Run B 5 (pre 8000) 600 y)
    (target : 0.9 * produced z 600 ≤ produced (pools y) 600) :
    71.93599 + free B y 575 ≤ B 575 := by
  have early := k.by_time h (by norm_num) (by norm_num) target (t := 575) (by norm_num)
  linarith only [early]

/-- With no additions through second 575 inclusive, the target is impossible. -/
theorem quiet_prefix (pre z : ℝ → X) (B : ℝ → ℝ) (y : ℝ → Y)
    (h : Change 0 pre z) (k : Budget.Run B 5 (pre 8000) 600 y) (hb : B 575 = 0) :
    produced (pools y) 600 < 0.9 * produced z 600 := by
  by_contra! target
  have early := by_second_575 pre z B y h k target
  linarith only [hb,early,k.free_nonneg (by norm_num : (575 : ℝ) ∈ Icc 0 600)]

/-! A particularly simple counterexample puts the entire addition
at the terminal instant. This increases the free donor by the same
amount, leaving gross production unchanged. Thus even a very large
total supply alone cannot guarantee success.
-/

/-- Any nonnegative terminal addition can leave the output below 65.51%. -/
theorem terminal_only (pre z : ℝ → X) (h : Change 0 pre z) (q : ℝ) (hq : 0 ≤ q) :
    ∃ y, Budget.Run (stepAt 600 q) 5 (pre 8000) 600 y ∧
      produced (pools y) 600 < 0.6551 * produced z 600 := by
  obtain ⟨y,d,x,k,r,hd,hx,_,he⟩ := no_additions pre z h 600 (by norm_num)
  refine ⟨y,?_,?_⟩
  · simpa only [zero_add] using k.terminal_addition (by norm_num) hq
  have same : produced (pools y) 600 = produced x 600 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 600)] at ht
    exact congrArg gross (he ht)
  rw [same]
  exact (finite_gap pre z x d 600 h r (by norm_num) hd hx).2.2

/-! The bounds are necessary conditions. They establish neither
attainability nor a latest sufficient arrival time. They apply to
the stated equations. Matching the equations to the source file and
judging their biological adequacy remain separate questions.
-/

end Palmitate.Notebook
