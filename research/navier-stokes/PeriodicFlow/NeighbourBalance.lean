import PeriodicFlow.NeighbourVariable

/-! Exact time balance at any fixed real weight on the retained frequencies.
The nonlinear term is signed and the viscous term is nonnegative. -/
namespace PeriodicFlow
open Set MeasureTheory
open scoped InnerProductSpace

variable {N T t : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}

theorem band_stock_cont (cut : LogCut N T Z u f) (w : RefGrid → ℝ) :
    ContinuousOn (bandStock N u w) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)

theorem band_diss_cont (cut : LogCut N T Z u f) (w : RefGrid → ℝ) :
    ContinuousOn (bandDiss N u w) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)

theorem band_flow_cont (cut : LogCut N T Z u f) (w : RefGrid → ℝ) :
    ContinuousOn (triFlow N u (fun k => w k ^ 2)) (Icc 0 T) := by
  have force := cut.path.vel.accel refDirection ref_direction_unit
  exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
    ((cut.path.vel.cont k).inner ((force.cont k).const_smul (frequency k)))

private theorem weighted_pair_cont (cut : LogCut N T Z u f) (w : RefGrid → ℝ)
    (k q : RefGrid) :
    ContinuousOn (fun r => (w k ^ 2 - w q ^ 2) *
      triExchange (velocity frequency (u r)) k q) (Icc 0 T) := by
  let v := fun r => velocity frequency (u r)
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 T) := cut.path.vel.cont k
  have work : ContinuousOn (fun r => Complex.I * ⟪refVector k, v r (k-q)⟫_ℂ *
      ⟪v r k, v r q⟫_ℂ) (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg

theorem skip_rate_cont (cut : LogCut N T Z u f) (w : RefGrid → ℝ) (h : ℝ) :
    ContinuousOn (skipRate N u w h) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ =>
    weighted_pair_cont cut w k q

theorem jump_rate_cont (cut : LogCut N T Z u f) (w : RefGrid → ℝ) (h η : ℝ) :
    ContinuousOn (jumpRate N u w h η) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ =>
    weighted_pair_cont cut w k q

theorem band_stock_deriv (cut : LogCut N T Z u f) (ht : t ∈ Ioo (0:ℝ) T)
    (w : RefGrid → ℝ) :
    HasDerivAt (bandStock N u w)
      (2 * (triFlow N u (fun k => w k ^ 2) t - bandDiss N u w t)) t := by
  let S := (log_finite N).toFinset
  let v := fun s => velocity frequency (u s)
  let F := velocity frequency (flux refDirection (v t))
  let rate := fun k => w k ^ 2 * (2 * inner ℝ (v t k) (F k - frequency k ^ 2 • v t k))
  have step (k : RefGrid) (hk : k ∈ S) :
      HasDerivAt (fun s => w k ^ 2 * ‖v s k‖ ^ 2) (rate k) t := by
    have keep : frequency k ≤ N := (log_finite N).mem_toFinset.mp hk
    have d := (cut.path.eqn k t ht).const_smul (frequency k)
    rw [cut.source t (Ioo_subset_Icc_self ht) k, ite_eq_left keep, smul_sub,
      smul_comm (frequency k)] at d
    have cv : HasDerivAt (fun s => v s k) (F k - frequency k ^ 2 • v t k) t := d
    exact cv.norm_sq.const_mul (w k ^ 2)
  have raw : HasDerivAt (bandStock N u w) (∑ k ∈ S, rate k) t :=
    HasDerivAt.fun_sum (u := S) (A := fun k s => w k ^ 2 * ‖v s k‖ ^ 2) step
  convert raw using 1
  unfold triFlow bandDiss
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold rate F v
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The same identity holds for all terminal readings on one exact cutoff path. -/
theorem band_stock_balance (cut : LogCut N T Z u f) (ht : t ∈ Icc (0:ℝ) T)
    (w : RefGrid → ℝ) :
    bandStock N u w t = bandStock N u w 0 + 2 *
      ((∫ r in (0:ℝ)..t, triFlow N u (fun k => w k ^ 2) r) -
        ∫ r in (0:ℝ)..t, bandDiss N u w r) := by
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  have i := ((band_flow_cont cut w).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have j := ((band_diss_cont cut w).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((band_stock_cont cut w).mono sub)
    (fun _ hr => band_stock_deriv cut ⟨hr.1, hr.2.trans_le ht.2⟩ w) ((i.sub j).const_mul 2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i j] at eq
  rw [eq, add_sub_cancel]

end PeriodicFlow
