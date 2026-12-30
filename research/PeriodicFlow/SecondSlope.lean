import PeriodicFlow.LogObstruction

/-! The squared cutoff outgrows the linear radius in the logarithmic
threshold. A linear choice of Young's parameter then bounds the error
from the allowed discrepancy independently of the doubling index. -/
namespace PeriodicFlow
open Filter

private theorem second_radius_slope {b R : ℝ} (hr : 0 < R) (pos : 0 < b)
    (hb : b < 8 * Real.log 2) :
    ∀ᶠ i : ℕ in atTop, (1+2*((i:ℝ)+1))*R < (2^i)^2 ∧
      b*(i:ℝ) < logThreshold ((2^i)^2) ((1+2*((i:ℝ)+1))*R) := by
  let d := (8 * Real.log 2 - b) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hb)
  let c := d / (8*R)
  have hc : 0 < c := by unfold c; positivity
  have eq : 8*c*R = d := by unfold c; field_simp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    ((12*c*R - 2 - 4*Real.log c)/d)] with i hi
  rw [div_lt_iff₀ hd] at hi
  let r := (1+2*((i:ℝ)+1))*R
  have rp : 0 < r := by unfold r; positivity
  have np : 0 < ((2:ℝ)^i)^2 := by positivity
  have tangent := Real.log_le_sub_one_of_pos (mul_pos hc rp)
  rw [Real.log_mul hc.ne' rp.ne'] at tangent
  have growth : b*i < 4*(Real.log (((2:ℝ)^i)^2) - Real.log r) - 2 := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have slope := congrArg (fun x : ℝ => x * i) eq
    dsimp only [r, d] at tangent slope hi ⊢
    linarith only [tangent, slope, hi]
  constructor
  · by_contra! h
    have low := Real.log_le_log np h
    linarith only [growth, low, show 0 ≤ b*i by positivity]
  change b*i < logThreshold _ r
  rw [logThreshold, Real.log_div np.ne' rp.ne']
  exact growth.trans_le (le_add_of_nonneg_right (by positivity))

private theorem second_young_slope {a b : ℝ} (pos : 0 < b) (ab : a < b) :
    ∀ᶠ i : ℕ in atTop, ∃ p : ℝ, 0 < p ∧ (2*p+1)*b*i +
      (2*p)*(2*p+1) * (1/((1+2*((i:ℝ)+1))*((i:ℝ)+1))) ≤ 2*p*(b*((i:ℝ)+1)-a) := by
  let L := b / (b-a)
  have hl : 0 < L := div_pos pos (sub_pos.mpr ab)
  have eq : L * (b-a) = b := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (2*L*(2*L+1)/b)] with i hi
  rw [div_lt_iff₀ pos] at hi
  let j := (i:ℝ)+1
  have hj : 0 < j := by unfold j; positivity
  have err : (2*(L*j))*(2*(L*j)+1) * (1/((1+2*j)*j)) ≤ 2*L*(2*L+1) := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    calc
      _ = 2*L*j * (2*(L*j)+1) := by ring
      _ ≤ 2*L*j * ((2*L+1)*(1+2*j)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hl, hj, mul_pos hl hj]
      _ = _ := by ring
  refine ⟨L*j, mul_pos hl hj, ?_⟩
  have slope := congrArg (fun x : ℝ => x * j) eq
  dsimp only [j] at err slope ⊢
  linarith only [err, slope, hi, pos]

/-- Every pair of positive slopes strictly below the threshold is
admissible beyond one common starting index. -/
theorem second_eventual {a b R : ℝ} (hr : 0 < R) (ha : 0 < a) (ab : a < b)
    (hb : b < 8 * Real.log 2) :
    ∀ᶠ i : ℕ in atTop, (1+2*((i:ℝ)+1))*R < (2^i)^2 ∧
      b*(i:ℝ) < logThreshold ((2^i)^2) ((1+2*((i:ℝ)+1))*R) ∧
      ∃ p : ℝ, 0 < p ∧ (2*p+1)*b*i +
        (2*p)*(2*p+1) * (1/((1+2*((i:ℝ)+1))*((i:ℝ)+1))) ≤ 2*p*(b*((i:ℝ)+1)-a) :=
  (second_radius_slope hr (ha.trans ab) hb).and
    (second_young_slope (ha.trans ab) ab) |>.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩

end PeriodicFlow
