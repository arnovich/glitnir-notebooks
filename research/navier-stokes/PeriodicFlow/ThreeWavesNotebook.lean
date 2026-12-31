import PeriodicFlow.MultiMargin
import PeriodicFlow.AxisSynthesis

/-! # Large flows with room for a disturbance

Can the initial velocity grow without shrinking the safety margin? Take
three waves, then thirty, then three hundred. In our weighted Fourier norm
the size grows like the square root of the wave count. The same ball of
radius $3/16$ around each centre still gives global smoothness.

We work in the periodic box of side $2\pi$ with unit viscosity and no
external force. All disturbances are smooth, real, divergence-free and
mean zero. The result also gives uniqueness of velocity among smooth
periodic solutions.
-/

namespace PeriodicFlow.Notebooks

/-! ## The three waves

The first field is

$$
 Z_3=\frac{2}{\sqrt3}\left(
   \sin x\,e_2+32\sin(32y)\,e_3+1024\sin(1024z)\,e_1\right).
$$

Each wave points across its own direction of variation. A wave cannot
carry itself along its gradient. It can carry another wave. For instance,
the first wave transports the second in the $y$ direction. Their
interaction produces a component at $(1,32,0)$ perpendicular to that
wave vector, so the pressure projection leaves it in place.
-/

/-- An initially absent mode has nonzero projected nonlinear forcing. -/
theorem waves_interact :
    let k := axisKey 0 1 + axisKey 1 32
    multiCenter 3 k = 0 ∧ flux refDirection (multiCenter 3) k ≠ 0 := by
  exact multi_first (N := 3) (by decide)

/-! ## Two sums with different behaviour

For $N$ waves set $h_j=32^j$ and $a=2/\sqrt N$, cycling coordinate
directions as above. Wave $j$ has amplitude $a h_j$. Its two Fourier
coefficients contribute a total of $a$ to

$$
 X(v)=\sum_{k\ne0}\frac{|\widehat v_k|}{|k|}.
$$

Distinct radii give disjoint supports. Adding the contributions gives
$Na=2\sqrt N$. Squaring before we add gives $Na^2=4$. The second
quantity controls the stability argument.
-/

/-- For every positive count the sum of the squared contributions is four. -/
theorem waves_squared {N : ℕ} (hN : 0 < N) :
    (∑ _j : Fin N, multiSlope N ^ 2) = 4 := by
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    multiSlope,div_pow,Real.sq_sqrt pos.le]
  field_simp
  norm_num

/-! ### Where the radius comes from {fold}

Heat multiplies a mode of radius $h$ by $e^{-h^2 t}$. For $i<j$ the
time integral that bounds interaction is

$$
 \int_0^\infty h_i h_j e^{-(h_i^2+h_j^2)t}\,dt
 =\frac{h_i h_j}{h_i^2+h_j^2}\le 32^{-(j-i)}.
$$

There are at most $N$ pairs at each positive gap. Multiplication by
$a^2$ and summation of the geometric series give a bound $4/31$.
The diagonal contributes $4/4=1$ to the exponent. The resulting
strict inequality has very little slack.
-/

/-- The interaction bound and the initial disturbance fit the stability test. -/
theorem waves_margin :
    ((3:ℝ)/16 + 4/31) * Real.exp (1 + 4/31) < 1 := by
  exact guard_pass (by norm_num [SupportPass])

/-! ## Put the estimates together

Apply the separated-shell theorem with ratio $32$ and squared sum
$4$. Lean checks the radius of every supported mode, the size of every
wave and the vanishing self-interaction. The theorem covers disturbances
with infinitely many frequencies. In the statements below `field` takes
the Fourier series back to physical space.
-/

/-- One construction gives the exact size, genuine interaction and a uniform radius. -/
theorem waves_global {n : ℕ} (hn : 0 < n) :
    let Z := multiCenter (3*n)
    let k := axisKey 0 1 + axisKey 1 32
    mass (inverseWeight Z) = 2 * Real.sqrt (3*(n:ℝ)) ∧
    Z k = 0 ∧ flux refDirection Z k ≠ 0 ∧
    ∀ w, SpatialPerturbation (3/16) w → NoBlowup (field Z + w) := by
  have count : 0 < 3*n := by omega
  obtain ⟨absent,active⟩ := multi_first (N := 3*n) (by omega)
  refine ⟨?_,absent,active,?_⟩
  · rw [multi_mass,Nat.cast_mul,Nat.cast_ofNat]
  intro w hw
  have pos (i : Fin (3*n)) : (0:ℝ) < multiFreq i := by exact_mod_cast multi_pos i
  have slope : 0 ≤ multiSlope (3*n) := by unfold multiSlope; positivity
  refine separated_shells (U := multiWave) (a := fun _ => multiSlope (3*n))
    (by norm_num : (1:ℝ) < 32) pos multi_gap (waves_squared count).le
    multi_wave_data ?_ ?_ ?_ ?_ w hw
  · intro i k hk
    rw [multi_wave_radius i k hk]
  · intro i
    exact (axis_size _ _ _ _).trans_eq (abs_of_nonneg (mul_nonneg slope (pos i).le))
  · exact fun i => multi_axis_cancel (multi_transverse i) _ _
  rw [Real.exp_neg,← one_div,lt_div_iff₀ (Real.exp_pos _)]
  convert waves_margin using 1
  norm_num

/-! ## Beyond any prescribed size

Choose the number of triples larger than $R^2$. The size now exceeds
$R$, while the same disturbance allowance remains valid.
-/

/-- Every proposed upper bound for the sizes of these centres is exceeded. -/
theorem waves_unbounded (R : ℝ) :
    ∃ n : ℕ, R < mass (inverseWeight (multiCenter (3*n))) ∧
      ∀ w, SpatialPerturbation (3/16) w → NoBlowup (field (multiCenter (3*n)) + w) := by
  obtain ⟨n,big⟩ := exists_nat_gt (R^2)
  have hn : 0 < n := by exact_mod_cast (sq_nonneg _).trans_lt big
  obtain ⟨size,_,_,safe⟩ := waves_global hn
  refine ⟨n,?_,safe⟩
  rw [size]
  have larger : R^2 < 3*(n:ℝ) := by linarith only [big,sq_nonneg R]
  have gap := Real.sqrt_lt_sqrt (sq_nonneg _) larger
  rw [Real.sqrt_sq_eq_abs] at gap
  linarith only [gap,le_abs_self R,abs_nonneg R]

/-! ### Could a simpler field explain this? {fold}

A plane through the origin misses one coordinate axis. A single sphere
about the origin can contain only one of our radii. Each kind of
support therefore misses at least a third of the waves. Even allowing
the full disturbance, the distance from such spectra grows unboundedly.
-/

/-- The distance estimate applies throughout the closed ball. -/
theorem waves_distance (n : ℕ) {Y P : Spectrum} (hy : PhysicalData Y) (hp : PhysicalData P)
    (near : mass (inverseWeight Y - inverseWeight (multiCenter (3*n))) ≤ 3/16)
    (simple : ¬ FullSpan P ∨ ∃ d : ℝ, ∀ k, P k ≠ 0 → frequency k ^ 2 = d) :
    2 * Real.sqrt (3*(n:ℝ))/3 - 3/16 ≤ mass (inverseWeight Y - inverseWeight P) :=
  multi_family_distance n hy hp near simple

/-! ## Scope and source

The theorem uses separated frequencies and special polarizations at the
centre of each ball. Arbitrary large smooth data remain outside its scope.

In the accompanying Lean project, start with `AxisSynthesis.lean` for
the sine waves, `MultiInteraction.lean` for the new mode,
`SeparatedShells.lean` for stability and `MultiMargin.lean` for distance.
All files are in the `PeriodicFlow` directory.
-/

end PeriodicFlow.Notebooks
