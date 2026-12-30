import OneBitLimits.Parabola
import OneBitLimits.Prefix

/-! # The finite response time of the enzyme imposes a deadline

Even if the missing bit is supplied exactly, the two enzyme amounts
start out equal at the time T when the schedules first may differ.
The resulting bound on the metabolite correction is quadratic in t − T.
-/

namespace OneBitLimits
open MissingBit Set

variable {p : Plant} {x₀ : State} {v w : ℝ → ℝ} {x y : ℝ → State} {T : ℝ}

/-- The two enzyme amounts can separate at a rate of at most 14.5
whenever the loaded one is larger. Integrate from their last equality. -/
private theorem enzyme_lag (hd : p.decay = 202 / 25) (hi : Initial x₀)
    (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (hT : T ∈ horizon) (eq : x T 2 = y T 2) :
    ∀ t ∈ Icc T 25, y t 2 - x t 2 ≤ 29 / 2 * (t - T) := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have px := hx.bounds hd0 hv.policy hi
  have py := hy.bounds hd1 hw.policy hi
  let f := fun t => x t 2 + -1 * y t 2
  have bal := (hx.toIntegralSolution.coord 2).add ((hy.toIntegralSolution.coord 2).mul (-1))
  intro t ht
  have sub : Icc T t ⊆ horizon := Icc_subset_Icc hT.1 ht.2
  have initial : (Icc T t ∩ f ⁻¹' Ici 0).Nonempty :=
    ⟨T, ⟨le_rfl, ht.1⟩, show 0 ≤ f T by unfold f; linarith⟩
  have compact := (bal.cont.mono sub).upperSemicontinuousOn.isCompact_inter_preimage_Ici
      isCompact_Icc 0
  obtain ⟨a, ha, last⟩ := compact.exists_isGreatest initial
  have slope := bal.gain (δ := -(29 / 2)) (sub ha.1) (sub ⟨ht.1, le_rfl⟩) ha.1.2 (by
    intro b hb
    have mem : b ∈ Icc T t := ⟨ha.1.1.trans hb.1.le, hb.2.le⟩
    have hf : f b < 0 := lt_of_not_ge fun hge => (not_le_of_gt hb.1) (last ⟨mem, hge⟩)
    have h := sub mem
    have hgx := mul_le_mul_of_nonneg_right (growth_bounds p (px b h)).2 (px b h 2).1
    have hgy := mul_nonneg (growth_bounds p (py b h)).1 (py b h 2).1
    change -(29 / 2) ≤ (v b - (p.decay + growth p (x b)) * x b 2) +
      -1 * (w b - (p.decay + growth p (y b)) * y b 2)
    rw [hd]
    unfold f at hf
    linarith only [hf, (hv.2 b h).1, (hw.2 b h).2, hgx, hgy, enzyme_ceiling hd hi hv hd0 hx b h])
  have base : 0 ≤ x a 2 + -1 * y a 2 := ha.2
  linarith only [slope, base, ha.1.1]

/-- At positive defect W, the only adverse terms are the enzyme split
and differential growth. Completing the square bounds the latter by 0.023. -/
private theorem split_rate {u z e f g j h : ℝ}
    (hu : 0 ≤ u) (hz : 0 ≤ z) (he : e ≤ 1783 / 1000)
    (hg : g ∈ Icc (0 : ℝ) (13 / 250)) (hj : 0 ≤ j) (hh : 0 ≤ h)
    (heq : f - e ≤ 29 / 2 * h)
    (hw : 0 < 143 / 500 * u ^ 2 - (u - z)) :
    143 / 500 * (2 * u * (99 / 100 * e - (101 / 100 + g) * u)) -
      ((99 / 100 * e - (101 / 100 + g) * u) -
      (99 / 100 * f - (101 / 100 + j) * z - 101 / 100 * z)) <
      23 / 1000 + 72 / 5 * h := by
  have production := mul_nonpos_of_nonneg_of_nonpos hu
    (by linarith : 2 * (143 / 500) * (99 / 100 * e) - 101 / 100 ≤ 0)
  have quad : u - 2 * (143 / 500) * u ^ 2 ≤ 11 / 25 := by
    linarith [sq_nonneg (143 * u - 125)]
  have adverse := mul_le_mul_of_nonneg_left quad hg.1
  linarith only [production, adverse, hg.2, hw, mul_nonneg hj hz, heq, hh]

/-- Allow arbitrary distinct controls after time T. The initial defect
bound for common production remains valid up to a quadratic correction. -/
theorem split_defect (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (same : EqOn v w (Ico 0 T)) (hT : T ∈ Ioc 1 25)
    {A : ℝ} (hA : 0 < A)
    (bound : ∀ z, Run p (load (101 / 100) 1 true) (fixed v) x₀ z →
      143 / 500 * (x T 3)^2 - (x T 3 - z T 3) ≤ A) :
    ∀ t ∈ Icc T 25, 143 / 500 * (x t 3)^2 - (x t 3 - y t 3) ≤
      A + 23 / 1000 * (t - T) + 36 / 5 * (t - T)^2 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have px := hx.bounds hd0 hv.policy hi
  have py := hy.bounds hd1 hw.policy hi
  have hT' : T ∈ horizon := ⟨by linarith [hT.1], hT.2⟩
  obtain ⟨z, hz, _⟩ := well_posed p hd1 hv.policy hi
  have eq : z T = y T := prefix_eq hi hd1 hd1 hv hw hz hy hT'
    (fun _ _ => rfl) same (right_mem_Icc.mpr hT'.1)
  have he := (common_upstream p hd0 hv.policy hx.toIntegralSolution hz.toIntegralSolution
    px (hz.bounds hd1 hv.policy hi) T hT').2.2
  rw [eq] at he
  let W := fun t => 143 / 500 * (x t 3) ^ 2 - (x t 3 - y t 3)
  let r := fun t => rhs p (load (101 / 100) 1 false) (fixed v) t (x t) 3
  let q := fun t => rhs p (load (101 / 100) 1 true) (fixed w) t (y t) 3
  let W' := fun t => 143 / 500 * (2 * x t 3 * r t) - (r t - q t)
  let B := fun t => A + 23 / 1000 * (t - T) + 36 / 5 * (t - T)^2
  have hW : ContinuousOn W (Icc T 25) := by
    have sub : Icc T 25 ⊆ horizon := Icc_subset_Icc hT'.1 le_rfl
    have cu := (hx.toIntegralSolution.coord 3).cont.mono sub
    have cz := (hy.toIntegralSolution.coord 3).cont.mono sub
    exact (continuousOn_const.mul (cu.pow 2)).sub (cu.sub cz)
  have dW : ∀ t ∈ Ico T 25, HasDerivWithinAt W (W' t) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Ioo (1 : ℝ) 25 := ⟨hT.1.trans_le ht.1, ht.2⟩
    have du := step_metabolite_deriv hx t ht'
    have dz := step_metabolite_deriv hy t ht'
    have dw := ((du.fun_pow 2).const_mul (143 / 500)).sub (du.sub dz)
    norm_num at dw
    exact dw.hasDerivWithinAt
  have base : W T ≤ B T := by
    have h := bound z hz
    rw [eq] at h
    simpa [W, B] using h
  have dB : ∀ t, HasDerivAt B (23 / 1000 + 72 / 5 * (t - T)) t := by
    intro t
    have ds := (hasDerivAt_id' t).sub_const T
    have d := ((ds.const_mul (23 / 1000)).const_add A).fun_add ((ds.fun_pow 2).const_mul (36 / 5))
    convert d using 1
    norm_num
    ring
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary hW dW base dB ?_ ht
  intro s hs hwB
  have hs' : s ∈ horizon := ⟨hT'.1.trans hs.1, hs.2.le⟩
  have h1 : 1 ≤ s := (hT.1.trans_le hs.1).le
  have hgap := enzyme_lag hd hi hv hw hx hy hT' he s ⟨hs.1, hs.2.le⟩
  have hdt := sub_nonneg.mpr hs.1
  have hwpos : 0 < W s := by
    rw [hwB]
    unfold B
    positivity
  change 143 / 500 * (2 * x s 3 *
      (p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3))) -
    ((p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3)) -
      (p.a * y s 2 - (p.b + growth p (y s)) * y s 3 -
        removal p (load (101 / 100) 1 true s) (y s 3))) < _
  rw [ha, hb]
  simp only [removal, hk, load, h1, decide_true, Bool.true_and, ite_true, zero_mul,
    add_zero, div_one, sub_zero]
  exact split_rate (px s hs' 3).1 (py s hs' 3).1 (enzyme_ceiling hd hi hv hd0 hx s hs')
    (growth_bounds p (px s hs')) (growth_bounds p (py s hs')).1 hdt hgap hwpos

/-- Tracking in both histories requires at least this much defect. -/
private theorem band_floor {u z : ℝ} (hu : u ≤ 6 / 5) (hz : 4 / 5 ≤ z) :
    37 / 3125 ≤ 143 / 500 * u ^ 2 - (u - z) := by
  linarith [sq_nonneg (u - 6 / 5)]

/-- Even perfect disclosure at 3.97 cannot achieve the band at time 4
for this admitted plant. The schedules can otherwise be chosen freely. -/
theorem deadline (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (same : EqOn v w (Ico 0 (397 / 100)))
    (h0 : x 4 3 ≤ 6 / 5) (h1 : 4 / 5 ≤ y 4 3) : False := by
  have h := split_defect ha hb hd hk hi hv hw hx hy same (by norm_num)
    (A := 1 / 250) (by norm_num)
    (fun _ hz => parabola ha hb hd hk hi hv hx hz _ (by norm_num)) 4 (by norm_num)
  linarith only [h, band_floor h0 h1]

/-- At the lowest admitted initial metabolite, perfect disclosure at
2.991 cannot achieve the earlier target at time 3. -/
theorem deadline_early (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (hlow : x₀ 3 = 3 / 5) (same : EqOn v w (Ico 0 (2991 / 1000)))
    (h0 : x 3 3 ≤ 6 / 5) (h1 : 4 / 5 ≤ y 3 3) : False := by
  have h := split_defect ha hb hd hk hi hv hw hx hy same (by norm_num)
    (A := 11 / 1000) (by norm_num)
    (fun _ hz => parabola_early ha hb hd hk hi hv hx hz hlow _ (by norm_num)) 3 (by norm_num)
  linarith only [h, band_floor h0 h1]

end OneBitLimits
