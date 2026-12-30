import PeriodicFlow.TriadWitnessPath

/-! Exact signed transfers across two adjoining shells. These pairs of
initial fields depend on the scale and the desired excess over viscosity.
The common time interval need not be uniform in either parameter. -/
noncomputable section
namespace PeriodicFlow
open Set Filter
open scoped InnerProductSpace Topology

/-- All signed exchanges from (R/2,R] into (R,2R], with a prescribed weight. -/
def adjacentRate (N R : ℝ) (B : RefGrid → RefGrid → ℝ) (V : Spectrum) :=
  ∑ k ∈ (log_finite N).toFinset with R < frequency k ∧ frequency k ≤ 2*R,
    ∑ q ∈ (log_finite N).toFinset with R/2 < frequency q ∧ frequency q ≤ R,
      B k q * triExchange V k q

/-- Raw velocity exchange, counted once per low-to-high pair. -/
def adjacentEnergy (N R : ℝ) := adjacentRate N R (fun _ _ => 1)
/-- Signed contribution to the enstrophy balance from the same pairs. -/
def adjacentEnstrophy (N R : ℝ) :=
  adjacentRate N R (fun k q => frequency k ^ 2 - frequency q ^ 2)

theorem tri_exchange_scale (A : ℝ) (V : Spectrum) (k q : RefGrid) :
    triExchange (A • V) k q = A^3 * triExchange V k q := by
  change -(Complex.I * ⟪refVector k, A • V (k-q)⟫_ℂ * ⟪A • V k,A • V q⟫_ℂ).re =
    A^3 * -(Complex.I * ⟪refVector k, V (k-q)⟫_ℂ * ⟪V k,V q⟫_ℂ).re
  rw [← Complex.coe_smul, ← Complex.coe_smul A (V k), ← Complex.coe_smul A (V q),
    inner_smul_right, inner_smul_left, inner_smul_right]
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem adjacent_scale (N R A : ℝ) (B : RefGrid → RefGrid → ℝ) (V : Spectrum) :
    adjacentRate N R B (A • V) = A^3 * adjacentRate N R B V := by
  simp only [adjacentRate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
  rw [tri_exchange_scale]
  ring

variable {n : ℕ} {N : ℝ}

local notation "Q" => triadWitnessQ
local notation "K" => triadWitnessK

private theorem adjacent_triad (hn : 0 < n) (cut : 5 * n ≤ N)
    (B : RefGrid → RefGrid → ℝ) :
    adjacentRate N (4*n) B (triadWitness n 1) =
      (B (K n) (Q n) + B (-K n) (-Q n)) * (3*n) := by
  let V := triadWitness n 1
  let F := fun k q =>
    if 4*(n:ℝ) < frequency k ∧ frequency k ≤ 2*(4*n) then
      if 4*(n:ℝ)/2 < frequency q ∧ frequency q ≤ 4*n then
        B k q * triExchange V k q else 0
    else 0
  have zero (k q) (h : ⟪V k, V q⟫_ℂ = 0) : triExchange V k q = 0 := by
    change -(Complex.I * ⟪refVector k, V (k-q)⟫_ℂ * ⟪V k,V q⟫_ℂ).re = 0
    simp [h]
  have finite : adjacentRate N (4*n) B V =
      ∑ k ∈ witnessSupport n, ∑ q ∈ witnessSupport n, F k q := by
    refine Eq.trans (b := ∑ k ∈ (log_finite N).toFinset,
      ∑ q ∈ (log_finite N).toFinset, F k q) ?_ ?_
    · simp only [adjacentRate,Finset.sum_filter,F,Finset.sum_ite_irrel,Finset.sum_const_zero]
    symm
    refine (Finset.sum_congr rfl fun k _ => Finset.sum_subset (witness_subset cut)
      (f := F k) ?_).trans (Finset.sum_subset (witness_subset cut) ?_)
    · intro q _ hq
      have off : V q = 0 := witness_off _ _ _ hq
      simp [F,zero k q (by rw [off,inner_zero_right])]
    intro k _ hk
    have off : V k = 0 := witness_off _ _ _ hk
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [F,zero k q (by rw [off,inner_zero_left])]
  rw [finite]
  obtain ⟨p,p',_,_,k,k'⟩ := witness_modes hn 1
  have no (i j) (hi : V i = EuclideanSpace.single 2 1)
      (hj : ∃ c : ℂ, V j = EuclideanSpace.single 1 c) : triExchange V i j = 0 := by
    obtain ⟨c,hc⟩ := hj
    apply zero
    simp [hi,hc,EuclideanSpace.inner_single_right,EuclideanSpace.single]
  obtain ⟨_,_,u,u'⟩ := witness_shift hn 1
  have shift (i j) (h : V (i-j) = 0) : triExchange V i j = 0 := by
    change -(Complex.I * ⟪refVector i, V (i-j)⟫_ℂ * ⟪V i,V j⟫_ℂ).re = 0
    simp [h]
  obtain ⟨hp,hq,hk⟩ := witness_lengths n
  obtain ⟨f,_,f'⟩ := triad_witness_exchange hn 1
  have h : (0:ℝ) < n := by exact_mod_cast hn
  simp only [witness_sum hn]
  simp only [F,witness_neg,hp,hq,hk, no _ _ k ⟨_,p⟩, no _ _ k ⟨_,p'⟩,
    no _ _ k' ⟨_,p⟩, no _ _ k' ⟨_,p'⟩, shift _ _ u, shift _ _ u']
  simp [V,f,f', show ¬4*(n:ℝ) < 3*n by linarith, show 4*(n:ℝ) < 5*n by linarith,
    show 5*(n:ℝ) ≤ 2*(4*n) by linarith, show 4*(n:ℝ)/2 < 3*n by linarith,
    show 3*(n:ℝ) ≤ 4*n by linarith, show ¬5*(n:ℝ) ≤ 4*n by linarith]
  ring

/-- Only the 3n to 5n exchange and its conjugate contribute. -/
theorem neighbour_triad_rates (hn : 0 < n) (cut : 5 * n ≤ N) (A : ℝ) :
    adjacentEnergy N (4*n) (A • triadWitness n 1) = 6 * n * A^3 ∧
    adjacentEnstrophy N (4*n) (A • triadWitness n 1) = 96 * (n:ℝ)^3 * A^3 := by
  obtain ⟨_,hq,hk⟩ := witness_lengths n
  simp only [adjacentEnergy,adjacentEnstrophy,adjacent_scale,adjacent_triad hn cut,
    witness_neg,hq,hk]
  constructor <;> ring

theorem neighbour_scaled_data {V : Spectrum} (data : PhysicalData V) (A : ℝ) :
    PhysicalData (A • V) := by
  constructor
  · intro j
    simp only [Pi.smul_apply, norm_smul]
    simpa only [mul_left_comm ‖A‖] using (data.rapid j).mul_left ‖A‖
  · intro k j
    simp [data.real k j, Complex.real_smul]
  · intro k
    rw [Pi.smul_apply, ← Complex.coe_smul, inner_smul_right, data.div k, mul_zero]
  · simp [data.mean]

theorem neighbour_initial {A : ℝ} {z g : ℝ → Spectrum} (hn : 0 < n)
    (cut : 5 * n ≤ N) (path : LogCut N 1 (A • triadWitness n 1) z g) :
    velocity frequency (z 0) = A • triadWitness n 1 ∧
    viscRate N z 0 = 100 * (n:ℝ)^2 * A^2 ∧
    residenceViscosity N z 0 = 1924 * (n:ℝ)^4 * A^2 := by
  have start : velocity frequency (z 0) = A • triadWitness n 1 := by
    funext i
    rw [velocity,path.init]
    by_cases keep : frequency i ≤ N
    · rw [ite_eq_left keep,inverseWeight]
      by_cases hz : i = 0
      · simp [hz,(triad_witness_data hn 1).mean]
      rw [smul_smul,frequency,mul_inv_cancel₀ (mt (ref_length_zero i).mp hz),one_smul]
    have out : i ∉ witnessSupport n :=
      fun hi => keep ((log_finite N).mem_toFinset.mp (witness_subset cut hi))
    simp [keep,witness_off n 1 i out]
  refine ⟨start,?_⟩
  have expand (j : ℕ) :
      ∑ i ∈ (log_finite N).toFinset, frequency i ^ j * ‖velocity frequency (z 0) i‖ ^ 2 =
        2*((4*(n:ℝ))^j+(3*(n:ℝ))^j+(5*(n:ℝ))^j)*A^2 := by
    rw [start, ← Finset.sum_subset (witness_subset cut)
      (fun i _ hi => by simp [witness_off _ _ _ hi]), witness_sum hn]
    obtain ⟨hp,hq,hk⟩ := witness_lengths n
    obtain ⟨p,p',q,q',k,k'⟩ := witness_modes hn 1
    simp [p,p',q,q',k,k',EuclideanSpace.single,PiLp.norm_single,sq_abs,witness_neg,hp,hq,hk,
      norm_smul]
    ring
  unfold viscRate residenceViscosity
  rw [expand 2, expand 4]
  constructor <;> ring

private theorem adjacent_cont {Z : Spectrum} {u f : ℝ → Spectrum}
    (cut : LogCut N 1 Z u f) (R : ℝ) (B : RefGrid → RefGrid → ℝ) :
    ContinuousOn (fun s => adjacentRate N R B (velocity frequency (u s))) (Icc 0 1) := by
  let v := fun r => velocity frequency (u r)
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 1) := cut.path.vel.cont k
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => ?_
  have work : ContinuousOn (fun r => Complex.I * ⟪refVector k, v r (k-q)⟫_ℂ *
      ⟪v r k, v r q⟫_ℂ) (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg

theorem neighbour_persists {F G : ℝ → ℝ} (a : ContinuousOn F (Icc 0 1))
    (b : ContinuousOn G (Icc 0 1)) (h : F 0 < G 0) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), F s < G s := by
  have d := (b.sub a).continuousWithinAt (left_mem_Icc.mpr zero_le_one)
  have pos := (d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)).eventually_const_lt
    (sub_pos.mpr h)
  exact pos.mono fun _ hr => sub_pos.mp hr

/-- For either orientation the input can exceed any fixed multiple of
the corresponding total viscous rate, on a common positive initial interval.
The two exact trajectories have identical initial mode energies. -/
theorem neighbour_both_signs (hn : 0 < n) (cut : 5 * n ≤ N) (C : ℝ) :
    ∃ V W z g u f, PhysicalData V ∧ PhysicalData W ∧
      (∀ k, ‖V k‖ = ‖W k‖) ∧ LogCut N 1 V z g ∧ LogCut N 1 W u f ∧
      ∃ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) t,
        C * viscRate N z s < adjacentEnergy N (4*n) (velocity frequency (z s)) ∧
        adjacentEnergy N (4*n) (velocity frequency (u s)) < -(C * viscRate N u s) ∧
        C * residenceViscosity N z s <
          adjacentEnstrophy N (4*n) (velocity frequency (z s)) ∧
        adjacentEnstrophy N (4*n) (velocity frequency (u s)) <
          -(C * residenceViscosity N u s) := by
  let A := 21*(|C|+1)*(n:ℝ)
  have ha : 0 < A := by unfold A; positivity
  have pos : 0 < N := lt_of_lt_of_le (by positivity) cut
  have data := neighbour_scaled_data (triad_witness_data hn 1) A
  have data' := neighbour_scaled_data (triad_witness_data hn 1) (-A)
  obtain ⟨z,g,path⟩ := log_exists data pos zero_le_one
  obtain ⟨u,f,path'⟩ := log_exists data' pos zero_le_one
  have e : C * (100 * (n:ℝ)^2 * A^2) < 6*n*A^3 := by
    have cmp : 100*C*(n:ℝ) < 6*A := by
      unfold A
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg (abs_nonneg C) (Nat.cast_nonneg (α := ℝ) n),
        show (0:ℝ) < n by exact_mod_cast hn]
    linarith only [mul_lt_mul_of_pos_right cmp (by positivity : 0 < (n:ℝ)*A^2)]
  have en : C * (1924 * (n:ℝ)^4 * A^2) < 96*(n:ℝ)^3*A^3 := by
    have cmp : 1924*C*(n:ℝ) < 96*A := by
      unfold A
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg (abs_nonneg C) (Nat.cast_nonneg (α := ℝ) n),
        show (0:ℝ) < n by exact_mod_cast hn]
    linarith only [mul_lt_mul_of_pos_right cmp (by positivity : 0 < (n:ℝ)^3*A^2)]
  obtain ⟨v,d,p⟩ := neighbour_initial hn cut path
  obtain ⟨v',d',p'⟩ := neighbour_initial hn cut path'
  have pc {V : Spectrum} {a b : ℝ → Spectrum} (h : LogCut N 1 V a b) :
      ContinuousOn (residenceViscosity N a) (Icc 0 1) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((h.path.vel.cont k).norm.pow 2)
  have e₁ := neighbour_persists ((visc_rate_cont path).const_mul C)
    (adjacent_cont path (4*n) (fun _ _ => 1)) (by
      rw [v,d,← adjacentEnergy,(neighbour_triad_rates hn cut A).1]; exact e)
  have e₂ := neighbour_persists (adjacent_cont path' (4*n) (fun _ _ => 1))
    ((visc_rate_cont path').const_mul C).fun_neg (by
      rw [v',d',← adjacentEnergy,(neighbour_triad_rates hn cut (-A)).1]; linarith only [e])
  have e₃ := neighbour_persists ((pc path).const_mul C)
    (adjacent_cont path (4*n) (fun k q => frequency k ^ 2 - frequency q ^ 2)) (by
      rw [v,p,← adjacentEnstrophy,(neighbour_triad_rates hn cut A).2]; exact en)
  have e₄ := neighbour_persists (adjacent_cont path' (4*n) (fun k q => frequency k ^ 2 - frequency q ^ 2))
    ((pc path').const_mul C).fun_neg (by
      rw [v',p',← adjacentEnstrophy,(neighbour_triad_rates hn cut (-A)).2]; linarith only [en])
  obtain ⟨t,ht,good⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (e₁.and (e₂.and (e₃.and e₄)))
  refine ⟨_,_,z,g,u,f,data,data',?_,path,path',min t 1,⟨lt_min ht zero_lt_one,min_le_right _ _⟩,
    fun s hs => good ⟨hs.1,hs.2.trans (min_le_left _ _)⟩⟩
  intro k
  simp

end PeriodicFlow
