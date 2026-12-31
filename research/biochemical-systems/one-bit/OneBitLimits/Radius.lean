import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import OneBitLimits.Noise
import OneBitLimits.SharpDeadline

/-! # Evaluating the observation tradeoff

Near the tracking deadline the enzyme cannot instantly change. The
backward comparison contains a negative correction for the retained
enzyme. Written as a constant plus positive multiples of exponentials,
this bound is convex, so its maximum on a short interval is at an endpoint.
-/

namespace OneBitLimits
open MissingBit Set
noncomputable section

def lateEnvelope (h : ℝ) : ℝ :=
  6 / 5 * Real.exp (531 / 500 * h) - 945 / 1000 +
    145 / 1000 * Real.exp (187 / 100 * h) -
    99 / 100 * (1783 / 1000) / (707 / 100) * (1 - Real.exp (-(707 / 100 * h)))

@[simp] theorem lateEnvelope_zero : lateEnvelope 0 = 2 / 5 := by
  norm_num [lateEnvelope]

private theorem exp_chord (z : ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    Real.exp (a * z) ≤ a * Real.exp z + (1 - a) := by
  have est := convexOn_exp.2 (mem_univ z) (mem_univ (0 : ℝ))
    ha.1 (sub_nonneg.mpr ha.2) (by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using est

theorem lateEnvelope_max {h H R : ℝ} (hH : 0 < H) (hh : h ∈ Icc 0 H)
    (hR : 2 / 5 ≤ R) (hend : lateEnvelope H ≤ R) : lateEnvelope h ≤ R := by
  let a := h / H
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh.1 hH.le, (div_le_one hH).mpr hh.2⟩
  have e1 := exp_chord (531 / 500 * H) ha
  have e2 := exp_chord (187 / 100 * H) ha
  have e3 := exp_chord (-(707 / 100 * H)) ha
  have eq : a * H = h := div_mul_cancel₀ _ hH.ne'
  rw [show a * (531 / 500 * H) = 531 / 500 * h by rw [mul_left_comm, eq]] at e1
  rw [show a * (187 / 100 * H) = 187 / 100 * h by rw [mul_left_comm, eq]] at e2
  rw [show a * -(707 / 100 * H) = -(707 / 100 * h) by rw [mul_neg, mul_left_comm, eq]] at e3
  unfold lateEnvelope at *
  linarith only [e1, e2, e3, mul_le_mul_of_nonneg_left hend ha.1,
    mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr ha.2)]

private theorem exp_high (x : ℝ) (hx : x < 256) :
    Real.exp x ≤ 1 / (1 - x / 256)^256 := by
  have h : 0 < 1 - x / 256 := by linarith
  have est : (1 - x / 256)^256 ≤ Real.exp (-x) := by
    have e := pow_le_pow_left₀ h.le
      (by linarith [Real.add_one_le_exp (-x / 256)] : 1 - x / 256 ≤ Real.exp (-x / 256)) 256
    rw [← Real.exp_nat_mul] at e
    convert e using 2
    norm_num
    ring
  apply (le_div_iff₀ (pow_pos h _)).mpr
  rw [Real.exp_neg, ← one_div] at est
  rw [mul_comm]
  exact (le_div_iff₀ (Real.exp_pos _)).mp est

theorem lateEnvelope_check {H R : ℝ} (hH : H ∈ Icc (0 : ℝ) 1)
    (bound : 6 / 5 * (1 / (1 - (531 / 500 * H) / 256)^256) - 945 / 1000 +
      145 / 1000 * (1 / (1 - (187 / 100 * H) / 256)^256) -
      99 / 100 * (1783 / 1000) / (707 / 100) *
        (1 - 1 / (1 - (-(707 / 100 * H)) / 256)^256) ≤ R) : lateEnvelope H ≤ R := by
  unfold lateEnvelope
  apply le_trans _ bound
  apply sub_le_sub
  · apply add_le_add
    · exact sub_le_sub (mul_le_mul_of_nonneg_left (exp_high _ (by linarith [hH.2])) (by norm_num)) le_rfl
    · exact mul_le_mul_of_nonneg_left (exp_high _ (by linarith [hH.2])) (by norm_num)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sub_le_sub_left (exp_high _ (by linarith [hH.1])) _

variable {T δ s : ℝ}

/-- The two selected continuations start with exactly the same enzyme level.
The lower bound on residual enzyme for one and on the enzyme shortfall for
the other add up to a known quantity, eliminating the unknown common level. -/
theorem noise_late_curve (hs : s ∈ Icc (3 : ℝ) 4) (hδ : 0 ≤ δ)
    (h : NoiseCase T δ s) (ht : T ≤ s) : 2 * δ < lateEnvelope (s - T) := by
  obtain ⟨P, f, hr⟩ := h
  let i := f (P.reading false)
  let j := f (P.reading true)
  let x := P.x false i
  let y := P.x true j
  have hx := (P.sol false i).toIntegralSolution
  have hy := (P.sol true j).toIntegralSolution
  have hxmax : x s 3 ≤ 6 / 5 := (P.selected hδ hr (by linarith [hs.2]) false).2
  have hymin : 4 / 5 ≤ y s 3 := (P.selected hδ hr (by linarith [hs.2]) true).1
  have hd0 := demand_load P.amp 2 false
  have hd1 := demand_load P.amp 2 true
  have tt := P.time
  have st : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have sub : Ioo T s ⊆ horizon := Ioo_subset_Icc_self.trans (Icc_subset_Icc tt.1 st.2)
  have heq : x T 2 = y T 2 := by
    have hu := common_upstream _ hd0 (P.sched i).policy hx (P.sol true i).toIntegralSolution
      (P.physical false i) (P.physical true i) T tt
    have yt := (P.shared true i (right_mem_Icc.mpr tt.1)).symm.trans
      (P.shared true j (right_mem_Icc.mpr tt.1))
    exact hu.2.2.trans (congrFun yt 2)
  have down := retained_input (L := 0) (b := 531 / 500) (k := 707 / 100)
    (hx.coord 3) (hx.coord 2) tt st ht (by norm_num) (by norm_num) (by
      intro t h
      have px := P.physical false i t (sub h)
      change _ ≤ 99 / 100 * x t 2 - (101 / 100 + growth (instancePlant true) (x t)) * x t 3 -
        removal (instancePlant true) 0 (x t 3)
      simp only [removal, zero_mul, zero_div, sub_zero]
      dsimp [x]
      linarith only [mul_le_mul_of_nonneg_right (growth_bounds (instancePlant true) px).2 (px 3).1]) (by
      intro t h
      have px := P.physical false i t (sub h)
      change _ ≤ P.v i t - (202 / 25 + growth (instancePlant true) (x t)) * x t 2
      dsimp [x]
      linarith only [(P.sched i |>.2 t (sub h)).1,
        mul_le_mul_of_nonneg_right (growth_bounds (instancePlant true) px).2 (px 2).1])
  have const : Balance (fun _ => 1783 / 1000) (fun _ => 0) := by
    refine ⟨continuousOn_const, intervalIntegrable_const, ?_⟩
    intro a _ b _
    simp
  have up := retained_input (L := -(945 / 1000)) (b := 187 / 100) (k := 707 / 100)
    ((hy.coord 3).mul (-1)) (const.add ((hy.coord 2).mul (-1))) tt st ht
    (by norm_num) (by norm_num) (by
      intro t h
      have py := P.physical true j t (sub h)
      have hm := (py 3).1
      have upper := P.upper true j t (sub h)
      have active : load (1881 / 2000) 2 true t = 1881 / 2000 := by
        simp [load, ((P.after_switch hs.2 (by norm_num) hδ hr).trans h.1).le]
      have rem : 86 / 100 * y t 3 ≤ removal (instancePlant true) (1881 / 2000) (y t 3) := by
        change _ ≤ 1881 / 2000 * y t 3 / (1 + 1 / 20 * y t 3)
        dsimp [y]
        apply (le_div_iff₀ (by positivity)).mpr
        linarith only [hm, mul_le_mul_of_nonneg_right upper hm]
      change _ ≤ -1 * (99 / 100 * y t 2 - (101 / 100 + growth (instancePlant true) (y t)) * y t 3 -
        removal (instancePlant true) (load (1881 / 2000) 2 true t) (y t 3))
      rw [active]
      dsimp [y] at rem ⊢
      linarith only [rem, mul_nonneg (growth_bounds (instancePlant true) py).1 hm]) (by
      intro t h
      have py := P.physical true j t (sub h)
      have cap := enzyme_ceiling rfl P.init (P.sched j) hd1 (P.sol true j) t (sub h)
      change _ ≤ 0 + -1 * (P.v j t - (202 / 25 + growth (instancePlant true) (y t)) * y t 2)
      dsimp [y]
      linarith only [cap, (P.sched j |>.2 t (sub h)).2,
        mul_nonneg (growth_bounds (instancePlant true) py).1 (py 2).1])
  have sep := P.separated hs.2 (by norm_num) hr
  unfold Trial.gap at sep
  rw [← P.observation false i, ← P.observation true j] at sep
  unfold lateEnvelope
  dsimp [x, y] at heq hxmax hymin
  rw [heq] at down
  linarith only [sep, up, down,
    mul_le_mul_of_nonneg_right hxmax (Real.exp_pos (531 / 500 * (s - T))).le,
    mul_le_mul_of_nonneg_right hymin (Real.exp_pos (187 / 100 * (s - T))).le]

/-- The two bounds can be used at the same time. -/
theorem noise_joint (hs : s ∈ Icc (3 : ℝ) 4) (hδ : 0 ≤ δ)
    (h : NoiseCase T δ s) (ht : T ≤ s) :
    2 < T ∧ 2 * δ < min (errorEnvelope T) (lateEnvelope (s - T)) := by
  obtain ⟨hl, he⟩ := noise_curve hs.2 hδ h (ht.trans hs.2)
  exact ⟨hl, lt_min he (noise_late_curve hs hδ h ht)⟩

private theorem combine {B R : ℝ} (hs : s ∈ Icc (3 : ℝ) 4) (hδ : 0 ≤ δ)
    (h : NoiseCase T δ s) (hb : B < s) (hr : 2 / 5 ≤ R)
    (early : ∀ t ≤ B, errorEnvelope t ≤ R) (late : lateEnvelope (s - B) ≤ R) :
    2 * δ < R := by
  by_cases ht : T ≤ s
  · have hm := (noise_joint hs hδ h ht).2
    rcases le_total T B with hT | hT
    · exact (lt_min_iff.mp hm).1.trans_le (early T hT)
    · exact (lt_min_iff.mp hm).2.trans_le (lateEnvelope_max (by linarith : 0 < s - B)
        ⟨by linarith, by linarith⟩ hr late)
  · obtain ⟨P, f, hp⟩ := h
    linarith [P.separated hs.2 (by norm_num) hp, P.in_band hδ hp ⟨(not_le.mp ht).le, P.time.2⟩]

theorem saturated_limit (hδ : 0 ≤ δ) (h : NoiseCase T δ 4) : δ < 183 / 500 := by
  have cmp := combine (B := 3705 / 1000) (R := 732 / 1000) (by norm_num) hδ h
    (by norm_num) (by norm_num) (by
      intro t ht
      exact (errorEnvelope_bound ht (by norm_num)).trans (by norm_num))
    (lateEnvelope_check (by norm_num) (by norm_num))
  linarith

theorem saturated_limit_early (hδ : 0 ≤ δ) (h : NoiseCase T δ 3) : δ < 579 / 2000 := by
  have cmp := combine (B := 279 / 100) (R := 579 / 1000) (by norm_num) hδ h
    (by norm_num) (by norm_num) (by
      intro t ht
      exact (errorEnvelope_bound ht (by norm_num)).trans (by norm_num))
    (lateEnvelope_check (by norm_num) (by norm_num))
  linarith

theorem radius (hδ : 0 ≤ δ) (h : AdaptiveTime δ 4) : δ < 183 / 500 := by
  obtain ⟨t, ht⟩ := h (instancePlant true) startState start_admitted (1881 / 2000)
    (by norm_num) 2 (by norm_num)
  exact saturated_limit hδ ht

theorem radius_early (hδ : 0 ≤ δ) (h : AdaptiveTime δ 3) : δ < 579 / 2000 := by
  obtain ⟨t, ht⟩ := h (instancePlant true) startState start_admitted (1881 / 2000)
    (by norm_num) 2 (by norm_num)
  exact saturated_limit_early hδ ht

end
end OneBitLimits
