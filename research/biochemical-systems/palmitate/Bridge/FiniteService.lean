module

public import Bridge.Demand

/-!
# PA with one or two unsaturated chains

If the doubly unsaturated PA pool is already at least 10 µM, the
two separate saturation laws give a bound for one joint pool. The
mixed pool has half weight in both its concentration and its rate.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

variable {x : X} {s u m n q : ℝ} {z : ℝ → X} {t : ℝ}

theorem joint_saturation {p a : ℝ} (hp : 10 ≤ p) (ha : 0 ≤ a) :
    (p + a/2)/(10 + (p + a/2)) ≤ p/(10+p) + (a/(10+a))/2 := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ p = 10 + r := ⟨p-10, sub_nonneg.mpr hp, by ring⟩
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

/-- At first contact the old saturated progress bound is enough to
establish the 10 µM threshold on doubly unsaturated PA. -/
theorem abundant_uu (h : Feasible x) (hc : luCost x ≤ n)
    (hu : zu x = u) (hs : s ≤ zs x) (ho : s ≤ u)
    (hgap : 23.34 ≤ gapU (inventory x) s u n) : 10 ≤ Pk .uu x := by
  have hh := progress_u x
  rw [hu] at hh
  unfold rho ratio at hh
  ring_nf at hh
  unfold gapU at hgap
  linarith only [hh, hc, hs, ho, hgap, Pk_pos .ss h.pos, Pk_pos .uu h.pos]

def unused (x : X) := (Ls x - branch x)/2 + (1 + rho/2) * Lu x

theorem service_joint (h : Feasible x) (hp : 10 ≤ Pk .uu x)
    (hc : unused x ≤ m) (hu : zu x = u) (hy : 0 ≤ inventory x - u - m) :
    2.799 * (inventory x - u - m) / (14 + (inventory x - u - m)) ≤ ju x := by
  let v := Pk .uu x + Pk .mixed x/2
  have hp₀ := Pk_pos .uu h.pos
  have hm := Pk_pos .mixed h.pos
  have hv : 0 ≤ v := add_nonneg hp₀ (div_nonneg hm (by norm_num))
  have hs : vmax * (v/(10+v)) ≤ Jk .uu x + Jk .mixed x/2 := by
    have hh := mul_le_mul_of_nonneg_left (joint_saturation hp hm)
      (by norm_num [vmax] : 0 ≤ vmax)
    unfold v
    linarith only [hh, Jk_min .uu h.pos, Jk_min .mixed h.pos]
  have hg : inventory x - u - m ≤ 1.4 * v := by
    have he := progress_u_simple x
    rw [hu] at he
    change inventory x - u = unused x + (1+rho) * v at he
    unfold rho ratio at he
    linarith only [he, hc, hv]
  have hratio : (inventory x - u - m)/(14 + (inventory x - u - m)) ≤ v/(10+v) := by
    rw [div_le_div_iff₀ (by linarith only [hy]) (by positivity)]
    linarith only [hg]
  unfold ju
  rw [mul_div_assoc]
  calc
    _ ≤ 2.799 * (v/(10+v)) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ (1+rho) * (vmax * (v/(10+v))) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [rho, ratio, vmax]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num [rho, ratio])

theorem unused_bound (h : Feasible x) (hh : ∀ i, levelQ x i ≤ q) :
    unused x ≤ 1.19*q + 20 := by
  have hl := Lu_nonneg h.pos
  have hs := (waiting_at hh).resolve_right (not_lt.mpr hl)
  have he : 1.4*Lu x ≤ q := hh 2
  unfold unused rho ratio
  linarith only [hs, he, hl, h.branch_bounds.1]

theorem unused_early (h : Feasible x) (ha : Allocated x) (hi : inventory x ≤ 1102) :
    unused x ≤ 135 + 0.274 * inventory x := by
  have hn := h.inventory_pos
  have hf : factor (inventory x) ≤ 0.19 := by
    unfold factor
    rw [div_le_iff₀ (by positivity)]
    linarith only [hi]
  have hc : factor (inventory x) ≤ 0.0029 + 0.000140625 * inventory x := by
    unfold factor
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn, sq_nonneg (inventory x)]
  have he := unused_bound h (q := allowance (inventory x)) (by
    intro i
    linarith only [ha i, mul_nonneg (sub_nonneg.mpr hf) (Ls_nonneg h.pos),
      mul_nonneg (factor_pos hn).le (Lu_nonneg h.pos)])
  unfold allowance at he
  linarith only [he, hc, hn]

theorem Phase.unused_bounds (hz : Phase 0 8000 z) (h0 : z 0 = start) (ht : t ∈ Icc 0 8000) :
    unused (z t) ≤ 437 ∧ unused (z t) ≤ 135 + 0.274 * inventory (z t) := by
  have h := hz.feasible h0 ht
  have hh := unused_bound h (hz.backlog h0 ht)
  refine ⟨by linarith only [hh], ?_⟩
  rcases le_total (inventory (z t)) 1102 with hi | hi
  · exact unused_early h (hz.allowance_bound h0 ht) hi
  · linarith only [hh, hi]

/-- At small inventories this bound avoids a demand for nonempty PA. -/
theorem Feasible.zu_initial (h : Feasible x) :
    -10 - 0.4 * inventory x ≤ zu x := by
  have hl := progress_u_simple x
  have he : inventory x = stock x +
      (Pk .ss x + Pk .mixed x + Pk .uu x) + (Ls x + Lu x) := by
    unfold inventory warm
    rw [P_sum, partition_L]
  unfold rho ratio at hl
  linarith only [hl, he, stock_nonneg h.pos, h.branch_bounds.1, Ls_nonneg h.pos, Lu_nonneg h.pos,
    Pk_pos .ss h.pos, Pk_pos .mixed h.pos, Pk_pos .uu h.pos]

end Bridge
