import PeriodicFlow.LogPackPhysical
import PeriodicFlow.TriadDuration

/-! A short window with many near-sharp triads can still have arbitrarily
small total cost, uniformly in the observation frequency. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

/-- The factor 1/|k| cancels one factor in altitude² ≤ |k| |q|.
Consequently one frequency moment of kinetic energy suffices. -/
theorem triad_prefix_moment {u : ℝ → Spectrum} {t : ℝ} (H : ℝ)
    (summ : Summable fun k => ‖velocity frequency (u t) k‖) :
    triadPrefix H u H t ≤ mass (velocity frequency (u t)) ^ 2 *
      ∑ q ∈ (log_finite H).toFinset, frequency q * ‖velocity frequency (u t) q‖ ^ 2 := by
  let V := velocity frequency (u t)
  let S := (log_finite H).toFinset
  let e := fun q => frequency q * ‖V q‖ ^ 2
  have nn (q : RefGrid) : 0 ≤ e q := mul_nonneg (frequency_nonneg _) (sq_nonneg _)
  have shift (f : RefGrid ≃ RefGrid) : (∑ k ∈ S, ‖V (f k)‖) ≤ mass V := by
    have move : Summable fun k => ‖V (f k)‖ := f.summable_iff.mpr summ
    exact (move.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans_eq (f.tsum_eq fun k => ‖V k‖)
  have row (k : RefGrid) :
      (if 0 < frequency k ∧ frequency k ≤ H then triadInput H V k ^ 2 / frequency k else 0) ≤
        mass V * ∑ q ∈ S, ‖V (k-q)‖ * e q := by
    have pos := Finset.sum_nonneg (s := S) fun q _ => mul_nonneg (norm_nonneg (V (k-q))) (nn q)
    split
    · rename_i h
      rw [div_le_iff₀' h.1, ← mul_assoc]
      have moved : (∑ q ∈ S, frequency k * ‖V (k-q)‖) ≤ frequency k * mass V := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (shift (Equiv.subLeft k)) h.1.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right moved pos)
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun _ _ => mul_nonneg h.1.le (norm_nonneg _))
        (fun q _ => mul_nonneg (norm_nonneg _) (nn q)) (fun q _ => ?_)
      have alt : triadAltitude k q ^ 2 ≤ frequency k * frequency q := by
        rw [sq]
        exact mul_le_mul ((triad_altitude_le k q).trans (min_le_left _ _))
          ((triad_altitude_le k q).trans (min_le_right _ _)) (triad_altitude_nonneg _ _) h.1.le
      unfold e
      linarith only [mul_le_mul_of_nonneg_right alt
        (show 0 ≤ ‖V (k-q)‖ ^ 2 * ‖V q‖ ^ 2 by positivity)]
    · exact mul_nonneg (mass_nonneg _) pos
  refine (Finset.sum_le_sum (s := S) (fun k _ => row k)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq (mass V), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (shift (Equiv.subRight q)) (nn q)

variable {N T M H t : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}

private theorem cut_window_mass (cut : LogCut N T Z u f) (data : PhysicalData Z)
    (hN : 0 < N) (cap : mass Z ≤ M) (fit : T < window M) (ht : t ∈ Icc (0:ℝ) T) :
    logSize u t ≤ 2*(M+1) := by
  have hm := (mass_nonneg _).trans cap
  have init : logSize u 0 ≤ M := by
    refine le_trans ?_ cap
    exact (div_le_div_iff_of_pos_right hN).mp
      ((le_add_of_nonneg_left (mass_nonneg _)).trans (cut.initial data hN))
  have cont : ContinuousOn (logSize u) (Icc 0 T) := cut.path.vel.total
  by_contra! over
  obtain ⟨r,hr,hit,low⟩ := pack_contact (cont.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
    (init.trans (show M ≤ 2*(M+1) by linarith)) over.le
  have sub := hr.2.trans ht.2
  have budget : logBudget u r ≤ 1 := by
    have work := intervalIntegral.integral_mono_on (μ := volume) hr.1
      (((cont.mono (Icc_subset_Icc le_rfl sub)).pow 2).intervalIntegrable_of_Icc hr.1)
      intervalIntegrable_const (fun x hx => pow_le_pow_left₀ (mass_nonneg _) (low x hx) 2)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at work
    refine work.trans ((mul_le_mul_of_nonneg_right (sub.trans fit.le) (sq_nonneg _)).trans ?_)
    unfold window
    field_simp
    nlinarith
  have growth : Real.exp (logBudget u r / 4) ≤ 2 := by
    refine (Real.exp_le_exp.mpr (show logBudget u r / 4 ≤ 1/4 by linarith)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have bound := (peak_growth (cut.shorten sub) hN hr.1).trans
    (mul_le_mul init growth (Real.exp_pos _).le hm)
  linarith only [hit,bound]

private theorem cut_window_point (cut : LogCut N T Z u f) (data : PhysicalData Z)
    (hN : 0 < N) (cap : mass Z ≤ M) (fit : T < window M) (hH : H ≤ N)
    {n : ℝ} (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) T) :
    2*n * triadPrefix H u H t ≤ (2*(M+1))^2 * (n^2 * mass Z^2 + viscRate N u t) := by
  let V := velocity frequency (u t)
  let e := fun q => frequency q * ‖V q‖ ^ 2
  have pos (q : RefGrid) : 0 ≤ e q := mul_nonneg (frequency_nonneg _) (sq_nonneg _)
  have lim : 2*n * (∑ q ∈ (log_finite H).toFinset, e q) ≤ n^2 * mass Z^2 + viscRate N u t := by
    have energy : logKinetic N V ≤ mass Z^2 :=
      (cut.decay data hN t ht).trans (visc_squares _ (by simpa using data.rapid 0))
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (pack_grid_subset hH) (fun q _ _ => pos q))
      (by positivity)) (le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left energy
        (sq_nonneg n)) _))
    unfold logKinetic viscRate
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    unfold e V
    linarith only [mul_nonneg (sq_nonneg (n - frequency q))
      (sq_nonneg ‖velocity frequency (u t) q‖)]
  have b : mass V ≤ 2*(M+1) := cut_window_mass cut data hN cap fit ht
  refine le_trans (mul_le_mul_of_nonneg_left
    (triad_prefix_moment H (cut.path.vel.series t ht)) (by positivity)) ?_
  rw [mul_left_comm]
  exact mul_le_mul (pow_le_pow_left₀ (mass_nonneg _) b 2) lim
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => pos q)) (sq_nonneg _)

/-- The energy identity controls the time integral of the frequency
moment, uniformly in both the Galerkin and observation cutoffs. -/
theorem triad_cut_window_cost {i : ℕ} (cut : LogCut (2^i) T Z u f) (data : PhysicalData Z)
    (cap : mass Z ≤ M) (fit : T < window M) (hH : H ≤ (2:ℝ)^i)
    {n C : ℝ} (hn : 0 < n) (hc : 0 < C) (eq : T = C/n^2) :
    (∫ t in (0:ℝ)..T, triadPrefix H u H t) ≤ (M+1)^2 * M^2 * (1+2*C) / n := by
  have ht : 0 ≤ T := eq.symm ▸ (show 0 ≤ C/n^2 by positivity)
  have visc := (visc_rate_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have val := intervalIntegral.integral_mono_on ht
    (((triad_prefix_cont_at cut H H).intervalIntegrable_of_Icc ht).const_mul (2*n))
    ((intervalIntegrable_const.add visc).const_mul _)
    (fun _ hx => cut_window_point cut data (by positivity) cap fit hH hn hx)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const visc,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at val
  have loss := visc_loss_bound cut data (by positivity) (right_mem_Icc.mpr ht)
  unfold viscLoss at loss
  have scale : T*(n^2*mass Z^2) = C * mass Z^2 := by rw [eq]; field_simp
  rw [scale] at val
  have b := pow_le_pow_left₀ (mass_nonneg _) cap 2
  rw [le_div_iff₀ hn]
  linarith only [val,mul_le_mul_of_nonneg_left loss (sq_nonneg (M+1)),
    mul_le_mul_of_nonneg_left b (show 0 ≤ (M+1)^2*(1+2*C) by positivity)]

/-- On a short interval of length C/n², every observing frequency has
an O(1/n) cost bound depending only on C and initial Fourier mass. -/
theorem triad_window_cost {M C n H : ℝ} {Z : Spectrum} {v : ℝ → Wind} {p : ℝ → Scalar}
    (data : PhysicalData Z) (cap : mass Z ≤ M)
    (slab : LogSlab (field Z) (window M) v p) (hn : 0 < n) (hc : 0 < C)
    (fit : C/n^2 < window M) (hh : 1 ≤ H) :
    packCost v H 0 (C/n^2) ≤ (M+1)^2 * M^2 * (1+2*C) / n := by
  have ht : 0 < C/n^2 := by positivity
  choose u f cuts using fun i : ℕ => log_exists (N := (2:ℝ)^i) data (by positivity) ht.le
  have slabs : ∀ R : ℝ, 0 < R → R < C/n^2 → ∃ U > R, ∃ p, LogSlab (field Z) U v p :=
    fun _ _ h => ⟨_,h.trans fit,p,slab⟩
  refine le_of_tendsto (similarity_limit cuts data ht slabs hh (left_mem_Icc.mpr ht.le)) ?_
  have large := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
  filter_upwards [large] with i hi
  exact triad_cut_window_cost (cuts i) data cap fit hi hn hc rfl

/-- For every sufficiently high starting frequency, all the links
persist for C diffusion times. The cost converges to zero uniformly
over the observing frequency and the smooth solution. -/
theorem triad_chain_cost_eventually {a C ε : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hc : 0 < C) (he : 0 < ε) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ durationChain n L a C ∧
      ∀ v p, LogSlab (field (triadChainData n L)) (window (2*((L:ℝ)+2))) v p →
        ∀ H : ℝ, 1 ≤ H → packCost v H 0 (C/(n:ℝ)^2) ∈ Ico 0 ε := by
  let M := 2*((L:ℝ)+2)
  let b := (1+a)/2
  let δ := (1-a)/80
  have hb : 0 < 1-b := by unfold b; linarith
  have hd : 0 < δ := by unfold δ; linarith
  have hw := (window_spec (show 0 ≤ M by unfold M; positivity)).1
  have large (R : ℝ) : ∀ᶠ n : ℕ in atTop, R < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)
  filter_upwards [large ((L:ℝ)+1),large (b*((L:ℝ)+1)/(1-b)),
    large (Real.exp (16*C)*4*M^2*C/δ),large (C/window M),
    large ((M+1)^2 * M^2 * (1+2*C) / ε)] with n wide gap drift time room
  have unit : 1 < (n:ℝ) := (le_add_of_nonneg_left (Nat.cast_nonneg L)).trans_lt wide
  have pos := zero_lt_one.trans unit
  have hn : 0 < n := by exact_mod_cast pos
  have fit : C/(n:ℝ)^2 < window M := by
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm]
    exact (div_lt_iff₀ hw).mp (time.trans_le (le_self_pow₀ unit.le (by norm_num : 2 ≠ 0)))
  have dur : durationChain n L a C := by
    refine triad_duration_at ha ha' hc hn wide.le ?_ ?_ fit
    · have h := (div_lt_iff₀ hb).mp gap
      unfold b at h
      linarith only [h]
    · rw [mul_comm δ]
      exact ((div_lt_iff₀ hd).mp drift).le
  refine ⟨hn,dur,?_⟩
  intro v p slab H hh
  refine ⟨intervalIntegral.integral_nonneg dur.2.2.1.le (fun _ _ => triad_prefix_nonneg _ _ _ _),
    (triad_window_cost dur.1 dur.2.1 slab pos hc fit hh).trans_lt ?_⟩
  rw [div_lt_iff₀ pos,mul_comm ε]
  exact (div_lt_iff₀ he).mp room

/-- The same near-sharp chain can persist for any prescribed number
of diffusion times and spend arbitrarily little total prefix cost.
The data vary with n. -/
theorem triad_chain_cost_small {a C ε : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hc : 0 < C) (he : 0 < ε) (B : ℝ) (L : ℕ) :
    ∃ n : ℕ, B < (n:ℝ) ∧ 0 < n ∧ durationChain n L a C ∧
      ∀ v p, LogSlab (field (triadChainData n L)) (window (2*((L:ℝ)+2))) v p →
        ∀ H : ℝ, 1 ≤ H → packCost v H 0 (C/(n:ℝ)^2) < ε := by
  have large := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)
  obtain ⟨n,big,hn,dur,bound⟩ := (large.and (triad_chain_cost_eventually ha ha' hc he L)).exists
  exact ⟨n,big,hn,dur,fun v p slab H hh => (bound v p slab H hh).2⟩

end PeriodicFlow
