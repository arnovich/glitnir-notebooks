module

public import Bridge.Progress

/-! The two progress measures give lower bounds on conversion when
inventory is high relative to PL. A mixed PA contributes half to each
measure. The separate saturation denominators are retained. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover

variable {x : X} {s u ms mu q : ℝ}

theorem per_pair (k : Pair) (h : Feasible x) (q : ℝ) (hq : Pk k x ≤ q) :
    vmax * Pk k x ≤ Jk k x * (10 + q) := by
  have he := Jk_min k h.pos
  have hp := Pk_pos k h.pos
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hp])] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [hq]) (Jk_pos k h.pos))

theorem js_pos (h : Feasible x) : 0 ≤ js x :=
  mul_nonneg (by norm_num [ratio]) (add_nonneg (Jk_pos _ h.pos) (div_nonneg (Jk_pos _ h.pos) (by norm_num)))

theorem ju_pos (h : Feasible x) : 0 ≤ ju x :=
  mul_nonneg (by norm_num [rho, ratio]) (add_nonneg (Jk_pos _ h.pos) (div_nonneg (Jk_pos _ h.pos) (by norm_num)))

/-- Bound the combined output from PA carrying at least one saturated
chain using the larger denominator 10 + 2 Pss + Pmixed. -/
theorem service_s (h : Feasible x) (hc : lsCost x ≤ ms)
    (hs : zs x = s) (hgap : 0 ≤ inventory x - s - ms) :
    3.499 * (inventory x - s - ms) / (17.52 + (inventory x - s - ms)) ≤ js x := by
  let y := (1+ratio) * (Pk .ss x + Pk .mixed x/2)
  have hy : inventory x - s - ms ≤ y := by
    have hh := progress_s x
    rw [hs] at hh
    unfold y
    linarith only [hh,hc]
  have hs₀ := Pk_pos .ss h.pos
  have hm₀ := Pk_pos .mixed h.pos
  have hs' := per_pair .ss h (2*Pk .ss x + Pk .mixed x) (by linarith only [hs₀,hm₀])
  have hm' := per_pair .mixed h (2*Pk .ss x + Pk .mixed x) (by linarith only [hs₀])
  have hl : 3.499 * y ≤ js x * (17.52+y) := by
    unfold y js
    unfold ratio
    unfold vmax at hs' hm'
    linarith only [hs',hm', hs₀, hm₀, Jk_pos .ss h.pos, Jk_pos .mixed h.pos]
  have hg : 0 ≤ y := hgap.trans hy
  apply le_trans _ ((div_le_iff₀ (by linarith only [hg] : 0 < 17.52+y)).mpr hl)
  rw [div_le_div_iff₀ (by linarith only [hgap]) (by linarith only [hg])]
  linarith only [hy]

/-- At first contact of the unsaturated progress bound u, the other
progress bound s is still valid. This limits the contribution of mixed PA. -/
theorem service_u (h : Feasible x) (hc : luCost x ≤ mu)
    (hu : zu x = u) (hs : s ≤ zs x) (ho : s ≤ u)
    (hgap : 0 ≤ inventory x - u - mu - 0.667*(u-s)) :
    2.799 * (inventory x - u - mu - 0.667*(u-s)) /
      (23.34 + (inventory x - u - mu - 0.667*(u-s))) ≤ ju x := by
  have hh := progress_u x
  rw [hu] at hh
  unfold rho ratio at hh
  ring_nf at hh
  have hpu := Pk_pos .uu h.pos
  have hy : inventory x - u - mu - 0.667*(u-s) ≤ 2.334 * Pk .uu x := by
    linarith only [hh,hc,hs,ho,hpu,Pk_pos .ss h.pos]
  have hp : 2.799 * Pk .uu x ≤ ju x * (10+Pk .uu x) := by
    have he := per_pair .uu h (Pk .uu x) le_rfl
    have hj := Jk_pos .mixed h.pos
    unfold ju rho ratio
    unfold vmax at he
    ring_nf
    linarith only [he,hpu,hj,mul_nonneg hj hpu]
  apply le_trans _ ((div_le_iff₀ (by linarith only [hpu] : 0 < 10 + Pk .uu x)).mpr hp)
  rw [div_le_div_iff₀ (by linarith only [hgap]) (by linarith only [hpu])]
  linarith only [hy]

end Bridge
