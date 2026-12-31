import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Readout.Basic

/-! # A quadratic allowance for intervals between samples

Binding cancels in the first derivative of the total. The second derivative
is bounded throughout the loaded phase. This gives a quadratic allowance
even when the two sampling times have unequal distances to the query.
-/

namespace Readout
open Set SAIF

/-- If the slope can decrease at rate at most 2K, adding a quadratic
of second derivative 2K gives a convex function. Choose the quadratic to
vanish at both sample times. The slope need not itself be differentiable. -/
private theorem parabolic_bound {l r t gap limit K : ℝ} {f d : ℝ → ℝ}
    (ht : t ∈ Icc l r) (hgap : r - l ≤ gap) (hK : 0 ≤ K)
    (hf : ∀ s ∈ Icc l r, HasDerivWithinAt f (d s) (Icc l r) s)
    (low : ∀ s ∈ Icc l r, ∀ u ∈ Icc l r, s ≤ u → d s - d u ≤ 2*K * (u-s))
    (left : f l ≤ limit) (right : f r ≤ limit) :
    f t ≤ limit + K / 4 * gap ^ 2 := by
  let g (s : ℝ) := f s + K * ((s - l) * (s - r))
  let dg (s : ℝ) := d s + K * ((s - r) + (s - l))
  have first (s : ℝ) (hs : s ∈ Icc l r) : HasDerivWithinAt g (dg s) (Icc l r) s := by
    have ds := hasDerivWithinAt_id s (Icc l r)
    have prod := ((ds.sub_const l).mul (ds.sub_const r)).const_mul K
    rw [one_mul, mul_one] at prod
    exact (hf s hs).add prod
  have convex : ConvexOn ℝ (Icc l r) g := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc l r)
    · exact fun s hs => (first s hs).continuousWithinAt
    · exact fun s hs => ((first s (interior_subset hs)).mono interior_subset).differentiableWithinAt
    · intro s hs u hu su
      rw [((first s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv,
        ((first u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)).deriv]
      unfold dg
      linarith only [low s (interior_subset hs) u (interior_subset hu) su]
  have lr := ht.1.trans ht.2
  have bound : g t ≤ limit :=
    (convex.le_max_of_mem_Icc (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) ht).trans
      (max_le (by simpa [g] using left) (by simpa [g] using right))
  unfold g at bound
  linarith only [bound, mul_nonneg hK (sq_nonneg (2 * t - r - l)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr lr) hgap 2) hK]

/-- Apply the parabolic bound in both directions. -/
theorem interval_envelope {l r t target width gap K : ℝ} {f d : ℝ → ℝ}
    (ht : t ∈ Icc l r) (hgap : r - l ≤ gap) (hK : 0 ≤ K)
    (hf : ∀ s ∈ Icc l r, HasDerivWithinAt f (d s) (Icc l r) s)
    (slope : ∀ s ∈ Icc l r, ∀ u ∈ Icc l r, s ≤ u → |d u - d s| ≤ 2*K * (u-s))
    (left : |f l - target| ≤ width) (right : |f r - target| ≤ width) :
    |f t - target| ≤ width + K / 4 * gap ^ 2 := by
  obtain ⟨ll, lu⟩ := abs_le.mp left
  obtain ⟨rl, ru⟩ := abs_le.mp right
  apply abs_le.mpr
  constructor
  · have lower := parabolic_bound (f := fun s => -f s) (d := fun s => -d s)
      (limit := width - target) ht hgap hK (fun s hs => (hf s hs).neg)
      (fun s hs u hu su => by linarith only [(abs_le.mp (slope s hs u hu su)).2])
      (by linarith only [ll]) (by linarith only [rl])
    linarith only [lower]
  · have upper := parabolic_bound (limit := width + target) ht hgap hK hf
      (fun s hs u hu su => by linarith only [(abs_le.mp (slope s hs u hu su)).1])
      (by linarith only [lu]) (by linarith only [ru])
    linarith only [upper]

/-- In either phase, the total has second derivative
$u-2x+y+0.8y(L-c)-0.76c$. Its range lies in [−8,10]. -/
private theorem curvature_bound {p : State} {L : ℝ} (hL : L ≤ 2)
    (hp : physical L p) (hy : p 1 ≤ 13/5) :
    |field L p 0 - (p 0 - (p 1 + p 4) + 4/5 * p 4) + 4/5 * field L p 4 - 1| ≤ 9 := by
  have hr := control_range (hp 3).1
  have hu : control p ≤ 16/5 := hr.2.trans (by norm_num [alpha])
  have hx : p 0 ≤ 16/5 := (show p 0 ≤ alpha from (hp 0).2).trans (by norm_num [alpha])
  have hc : p 4 ≤ L := (hp 4).2
  change |control p - p 0 - (p 0 - (p 1 + p 4) + 4/5 * p 4) +
    4/5 * (p 1 * (L - p 4) - p 4 - p 4 / 5) - 1| ≤ 9
  apply abs_le.mpr
  constructor
  · linarith only [hr.1, hx, hc, hL, (hp 1).1, mul_nonneg (hp 1).1 (sub_nonneg.mpr hc)]
  · linarith only [hu, (hp 0).1, hy, (hp 4).1,
      mul_le_mul_of_nonneg_left (show L - p 4 ≤ 2 by linarith [(hp 4).1]) (hp 1).1]

/-- The rate of the total, in either phase. -/
noncomputable def rate (X : ℝ → State) (s : ℝ) : ℝ := X s 0 - total X s + 4/5 * X s 4

/-- Subtracting time from the rate centres the second derivative in [−9,9].
This shift cancels when comparing two trajectories. -/
theorem phase_change {L a b : ℝ} {X : ℝ → State} (hL : L ≤ 2) (h : solves L a b X)
    (hp : ∀ t ∈ Icc a b, physical L (X t)) (hy : ∀ t ∈ Icc a b, X t 1 ≤ 13/5)
    (s : ℝ) (hs : s ∈ Icc a b) (u : ℝ) (hu : u ∈ Icc a b) (su : s ≤ u) :
    |rate X u - rate X s - (u-s)| ≤ 9 * (u-s) := by
  let dd (t : ℝ) := field L (X t) 0 - rate X t + 4/5 * field L (X t) 4 - 1
  have change (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun v => rate X v - v) (dd t) (Icc a b) t := by
    have dx := hasDerivWithinAt_pi.mp (h t ht)
    exact (((dx 0).sub (total_rate h ht)).add ((dx 4).const_mul (4/5))).sub
      (hasDerivWithinAt_id t (Icc a b))
  have bound (t : ℝ) (ht : t ∈ Icc a b) : ‖dd t‖ ≤ 9 := by
    rw [Real.norm_eq_abs]
    exact curvature_bound hL (hp t ht) (hy t ht)
  have result := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le change bound hs hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr su),
    show rate X u - u - (rate X s - s) = rate X u - rate X s - (u-s) by ring] at result
  exact result

/-- Each query needs a pair of enclosing samples of the true total.
Calibration and measurement uncertainty must be included in `width`.
The pair may coincide, allowing a window of length zero. -/
theorem sample_envelope {τ a b target width gap : ℝ} {X : ℝ → State}
    (hτ : τ ∈ Icc (0 : ℝ) 100) (h : ResourceBounds τ X) (ha : τ ≤ a) (hb : b ≤ 100)
    (mesh : ∀ t ∈ Icc a b, ∃ l r, a ≤ l ∧ l ≤ t ∧ t ≤ r ∧ r ≤ b ∧ r - l ≤ gap ∧
      |total X l - target| ≤ width ∧ |total X r - target| ≤ width) :
    ∀ t ∈ Icc a b, |total X t - target| ≤ width + 5 / 4 * gap ^ 2 := by
  intro t ht
  obtain ⟨l, r, hal, hlt, htr, hrb, hgap, hl, hr⟩ := mesh t ht
  have sub : Icc l r ⊆ Icc τ (100 : ℝ) := Icc_subset_Icc (ha.trans hal) (hrb.trans hb)
  have hp (s : ℝ) (hs : s ∈ Icc τ (100 : ℝ)) :=
    peak hτ h.run h.before h.after h.material h.controller s ⟨hτ.1.trans hs.1, hs.2⟩
  refine interval_envelope (d := rate X) ⟨hlt, htr⟩ hgap (by norm_num)
    (fun s hs => (total_rate h.run.right (sub hs)).mono sub) ?_ hl hr
  intro s hs u hu su
  have bound := phase_change le_rfl h.run.right h.after hp s (sub hs) u (sub hu) su
  obtain ⟨low, high⟩ := abs_le.mp bound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Readout
