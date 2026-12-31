module

public import Bridge.Window

/-! Integrated post-event feedback bound and its scalar tests. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

variable {z : ℝ → State} {k t : ℝ}

theorem peak_budget (hz : Balance z (Icc 0 600)) (hd : Clamped z (Icc 0 600))
    (hk : k ∈ Icc (0 : ℝ) 2300) (hw : k ≤ (z 0).W) (ht : t ∈ Icc (0 : ℝ) 600) :
    (z t).W ≤ (z 0).W + (z 0).P + (z 0).L + budget k := by
  let a := driftPL (line k 0)
  let b := driftPL (line k 600)
  have f (s) (hs : s ∈ Icc (0 : ℝ) 600) :
      HasDerivWithinAt (fun u' => (z u').W + (z u').P + (z u').L -
        (a * u' + (b-a)*u'^2/1200))
        ((z s).B - (z s).removal - (a + (b-a)*s/600)) (Icc 0 600) s := by
    have d := hasDerivWithinAt_id s (Icc (0 : ℝ) 600)
    have h := (d.const_mul a).add (((d.pow 2).const_mul (b-a)).div_const 1200)
    apply ((((hz.dW s hs).add (hz.dP s hs)).add (hz.dL s hs)).sub h).congr_deriv
    norm_num
    ring
  have q (s) (hs : s ∈ Icc (0 : ℝ) 600) :
      (z s).B - (z s).removal - (a + (b-a)*s/600) ≤ 0 :=
    sub_nonpos.mpr ((drift_bound (hz.physical s hs) (line_bounds hk hs).1
      (line_floor hz hd hk hw hs)).trans (chord hk hs))
  have he := decreasing f q t ht
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 600) : 0 ≤ driftPL (line k s) :=
    drift_pos (line_bounds hk hs).1 (line_bounds hk hs).2
  have ha : 0 ≤ a := hp 0 (by norm_num)
  have hb : 0 ≤ b := hp 600 (by norm_num)
  have hx := hz.physical t ht
  change _ ≤ _ + 300*(a+b)
  linarith only [he,State.P_nonneg _ hx,State.L_nonneg _ hx,
    mul_nonneg ha (sq_nonneg (600-t)),mul_nonneg hb (sub_nonneg.mpr
      (pow_le_pow_left₀ ht.1 ht.2 2))]

def headroom (t k : ℝ) := (2870-t + 300*0.0005999*(line k 0+line k 600)) *
  (1200+line k 0)*(1200+line k 600) - 300*5385.72*(2400+line k 0+line k 600)

theorem scalar_budget (hk : k ∈ Icc (0 : ℝ) 2300) (hh : 0 ≤ headroom t k) :
    t + budget k ≤ 2870 := by
  have hp (s : ℝ) (h : s ∈ Icc (0 : ℝ) 600) : 0 < 1200 + line k s := by
    linarith only [(line_bounds hk h).1]
  have h₀ := hp 0 (by norm_num)
  have h₁ := hp 600 (by norm_num)
  unfold budget driftPL
  field_simp
  unfold headroom at hh
  linarith only [hh]

end Bridge
