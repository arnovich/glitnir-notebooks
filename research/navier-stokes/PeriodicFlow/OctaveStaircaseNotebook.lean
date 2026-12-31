import PeriodicFlow.TriadFixedStep
import PeriodicFlow.TriadStairWork
import PeriodicFlow.TriadStairTime

/-! # A staircase across one frequency octave

Can one velocity field put **every** exchange in a chain close to the
universal pair bound while the frequency doubles?

Yes. With 100 links all 100 can achieve at least **99.99%** of that
bound simultaneously, each with a positive sign. Repeating just one
step vector would force at least one end link down to 99% or less.
The key is to alternate two unit vectors.
-/

namespace PeriodicFlow.Notebooks
open Finset Set

/-! ## What is being optimized?

Use the unforced incompressible equations in a periodic box of side
$2\pi$ with unit viscosity. Write $v_k$ for a Fourier coefficient
and $p=k-q$ for the mode transporting an exchange from $q$ to $k$.
With $w_K(k)=\max(0,\min(|k|,2K-|k|))$, define
$$
 W_{kq}=-(w_K(k)-w_K(q))\,
 \mathrm{Re}\!\left(i(k\cdot v_p)(\overline{v_k}\cdot v_q)\right).
$$

The universal bound and the efficiency are
$$
 c_{kq}=\tfrac12|p|\sqrt{|k||q|}\,|v_k||v_p||v_q|,
 \qquad e_{kq}=|W_{kq}|/c_{kq}\le1.
$$
Take efficiency zero at zero capacity. A positive sign refers to the
tapered weight. The examples below stay on its increasing side.

## What every path must lose

Let $q_0,\ldots,q_L$ be any path with $|q_L|\ge 2|q_0|>0$.
Write $e_j=e_{q_{j+1},q_j}$. If $R$ is the largest radius visited,
each squared radial change is at most $32R^2(1-e_j)$. The path up to
its largest radius must cover at least $R/2$ in radius. By the
Cauchy–Schwarz inequality,
$$
 \frac{R^2}{4}\le L\cdot32R^2\sum_{j<L}(1-e_j).
$$
Hence some link loses at least the average deficit. The result even
allows a different physical spectrum and taper on every link.
-/

/-- A universal lower bound for the sum and for the largest individual loss. -/
theorem crossing_losses {V : ℕ → Spectrum} (phys : ∀ i, PhysicalData (V i))
    (K : ℕ → ℝ) (q : ℕ → RefGrid) {L : ℕ} (len : 0 < L)
    (start : 0 < frequency (q 0)) (cross : 2*frequency (q 0) ≤ frequency (q L)) :
    let loss := fun j => 1-triadEfficiency (K j) (V j) (q (j+1)) (q j)
    1/(128*(L:ℝ)) ≤ ∑ j ∈ range L, loss j ∧
    ∃ j < L, 1/(128*(L:ℝ)^2) ≤ loss j := by
  refine ⟨triad_octave_cost phys K q len start cross triad_comparable_rule,?_⟩
  obtain ⟨j,hj,bound⟩ := triad_octave_gap phys K q len start cross triad_comparable_rule
  exact ⟨j,hj,le_sub_comm.mp bound⟩

/-! ### Why a straight path cannot achieve this rate {fold}

Suppose the step $p$ is the same vector every time. The perpendicular
distance $h$ from the source to the line spanned by $p$ stays fixed.
An efficiency above 99% forces
$$
 3|k||q|<7h^2<4|k||q|.
$$
It also forces a short first step. Across a doubling, the first and
last links then need incompatible altitudes. The restriction below
only uses the two end efficiencies.
-/

/-- Equal vector steps force an end loss of at least one percent. -/
theorem crossing_straight {V : Spectrum} (phys : PhysicalData V) (K : ℝ)
    (q : ℕ → RefGrid) {m : ℕ} (start : 0 < frequency (q 0))
    (cross : 2*frequency (q 0) ≤ frequency (q (m+1)))
    (same : ∀ i < m, q (i+2) - q (i+1) = q (i+1) - q i) :
    triadEfficiency K V (q 1) (q 0) ≤ 99/100 ∨
    triadEfficiency K V (q (m+1)) (q m) ≤ 99/100 :=
  triad_fixed_gap triad_comparable_rule triad_shape_rule
    (v := fun _ => V) (fun _ => phys) (fun _ => K) q start cross same

/-! ## Turn the corner at every step

Take $L=2n$, start at $(n,n,0)$ and alternate steps $e_1,e_2$.
The first five horizontal positions for $n=2$ show the construction,
$$
 (2,2)\to(3,2)\to(3,3)\to(4,3)\to(4,4).
$$

For general $n$ use
$$
 q_j=(n+\lceil j/2\rceil,n+\lfloor j/2\rfloor,0),\quad K=|q_{2n}|.
$$
Set $v_{q_j}=e_3$, $v_{e_1}=i e_2$ and $v_{e_2}=i e_1$.
Add the conjugates at negative frequencies and put zero elsewhere.
Every vector is perpendicular to its frequency. Conjugate symmetry
makes the physical velocity real.

At each turn the transporting vector changes. A direct calculation
gives positive work and $e_j\ge1-1/L^2$ simultaneously. Thus the
lower bound on the worst loss is sharp in its power of $L$.
-/

/-- The explicit staircase and the total loss bounds hold for every positive even length. -/
theorem stair_sharp {n : ℕ} (hn : 0 < n) :
    let q := triadStairMode n
    let V := triadStairData n
    let K := frequency (q (2*n))
    PhysicalData V ∧ 0 < frequency (q 0) ∧ K = 2*frequency (q 0) ∧
      (∀ j < 2*n, 1 - 1/(2*(n:ℝ))^2 ≤ triadEfficiency K V (q (j+1)) (q j) ∧
        0 < (signedWeight K (q (j+1)) - signedWeight K (q j)) *
          triExchange V (q (j+1)) (q j)) ∧
      (∑ j ∈ range (2*n), (1-triadEfficiency K V (q (j+1)) (q j))) ∈
        Icc (1/(128*(2*(n:ℝ)))) (1/(2*(n:ℝ))) := by
  obtain ⟨phys,_,start,cross,forward⟩ := triad_stair_at hn
  refine ⟨phys,start,cross,?_,triad_stair_cost triad_comparable_rule hn⟩
  intro j hj
  obtain ⟨_,_,_,_,positive,efficient⟩ := forward j hj
  exact ⟨efficient,positive⟩

/-! ## The hundred-link example

Set $n=50$. A single field now supports all 100 positive exchanges,
each at least $1-1/100^2=0.9999$ efficient.
-/

/-- All one hundred inequalities refer to the same field and the same taper. -/
theorem stair_hundred :
    ∃ (V : Spectrum) (K : ℝ) (q : ℕ → RefGrid), PhysicalData V ∧
      0 < frequency (q 0) ∧ frequency (q 100) = 2 * frequency (q 0) ∧
      ∀ j < 100, 9999/10000 ≤ triadEfficiency K V (q (j+1)) (q j) ∧
        0 < (signedWeight K (q (j+1)) - signedWeight K (q j)) *
          triExchange V (q (j+1)) (q j) := by
  obtain ⟨V,K,q,phys,_,start,cross,links⟩ := triad_stair (n := 50) (by decide)
  refine ⟨V,K,q,phys,start,cross,?_⟩
  intro j hj
  obtain ⟨_,_,_,_,work,high⟩ := links j hj
  norm_num at high
  exact ⟨high,work⟩

/-! ### What happens in units of work? {fold}

The sum of fractional losses is between $1/(128L)$ and $1/L$ along
this path. Each loss must be multiplied by its own capacity to get
a shortfall in work. At unit amplitudes the sum of those shortfalls
stays between two positive constants, even as the sum of fractional
losses goes to zero.
-/

/-- This sum includes precisely the selected links of the unscaled field. -/
theorem stair_work_bounds {n : ℕ} (hn : 0 < n) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    let V := triadStairData n
    (∑ j ∈ range (2*n),
      (triadCapacity K V (q (j+1)) (q j) -
       (signedWeight K (q (j+1)) - signedWeight K (q j))*triExchange V (q (j+1)) (q j))) ∈
      Icc (1/512 : ℝ) 1 :=
  triad_stair_work triad_comparable_rule hn

/-! ## Can this last for positive time?

Yes, if the amplitudes can be small. Prescribe any $0<T<1/256$ and
any initial Fourier mass ceiling $0<M\le1$. Multiply the initial
field by a single sufficiently small positive factor. In one smooth
solution, all 100 selected exchanges then stay positive and above
**99.98%** efficiency throughout $[0,T]$.

### What changes under rescaling? {fold}

The efficiency ratio cancels positive scalings of the participating
coefficients. The nonlinear error of a heat approximation is quadratic
in the initial amplitude. After undoing the heat factors the error can
therefore be made small relative to each starting coefficient. The
required scaling can be exponentially small in $K^2T$.

The unsigned observation in the next proof is
$$
 Q(H)=\int_0^T\sum_{0<|k|\le H}\frac{1}{|k|}
 \left(\sum_{|q|\le H}h(k,q)|v_{k-q}||v_q|\right)^2\,dt,
$$
where $h(k,q)$ is the perpendicular distance above, set to zero when
$k=q$. A common upper bound for every $H\ge1$ tends to zero as
$M$ decreases. High efficiency can coexist with very small total cost.
-/

/-- A common physical solution realizes all the selected comparisons on the same interval. -/
theorem stair_hundred_time {M T : ℝ} (pos : 0 < M) (small : M ≤ 1)
    (ht : 0 < T) (fit : T < 1/256) :
    let q := triadStairMode 50
    let K := frequency (q 100)
    ∃ α : ℝ, 0 < α ∧ mass (α • triadStairData 50) ≤ M ∧
    ∃ v p, LogSlab (field (α • triadStairData 50)) (window M) v p ∧
      (∀ H : ℝ, 1 ≤ H → packCost v H 0 T ≤ (M+1)^2 * M^2 * (1+2*T)) ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ j < 100,
        let V := coefficient (v t)
        9998/10000 < triadEfficiency K V (q (j+1)) (q j) ∧
        0 < (signedWeight K (q (j+1)) - signedWeight K (q j)) *
          triExchange V (q (j+1)) (q j) := by
  have within : T < window 1 := by norm_num [window]; exact fit
  obtain ⟨_,_,α,scale,_,cap,v,p,slab,cost,all⟩ :=
    triad_stair_time_mass triad_comparable_rule (n := 50) (by decide) pos small ht within
  refine ⟨α,scale,cap,v,p,slab,cost,?_⟩
  intro t h j hj
  obtain ⟨work,efficient⟩ := (all t h).1 j hj
  refine ⟨?_,work⟩
  norm_num at efficient ⊢
  exact efficient

/-! ## What the example leaves open

These fields have all the high modes present at the outset and are
independent of the third coordinate. Simultaneous positive exchanges
do not by themselves establish that energy moves from the first mode
to the last, or that a singularity can form from a fixed smooth field.

In the accompanying `PeriodicFlow` directory, `TriadCrossing.lean` and
`TriadFixedStep.lean` prove the obstructions. `TriadStair.lean` gives
the construction. `TriadStairWork.lean` and `TriadStairTime.lean`
separate absolute work, normalized loss and integrated cost.
-/

end PeriodicFlow.Notebooks
