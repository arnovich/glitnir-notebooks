import Tilt.Decay

/-! # The two limits and continuity of the lower one -/
namespace Chain.Tilt
open Set Filter Topology
noncomputable section

def low (w : Path) : ℝ := ⨅ t, U (w t)
def high (w : Path) : ℝ := ⨆ t, V (w t)

def finalR (w : Path) : ℝ := (low w+high w)/2
def finalD (w : Path) : ℝ := (high w-low w)/2

variable {d e t : ℝ} {w : Path}

namespace Shot
variable (q : Shot d e w)
include q

theorem floor (ht : 1 ≤ t) (u : ℝ) :
    U (w t)-10*energy (w t) ≤ U (w u) := by
  rcases le_total t u with h | h
  · exact q.u_tail ht h
  · exact (sub_le_self _ (mul_nonneg (by norm_num) (positive _))).trans (q.u_mono h)

theorem low_bdd : BddBelow (range fun t => U (w t)) :=
  ⟨_,forall_mem_range.mpr (q.floor (le_refl 1))⟩

theorem high_bdd : BddAbove (range fun t => V (w t)) := by
  refine ⟨V (w 1)+10*energy (w 1),forall_mem_range.mpr ?_⟩
  intro u
  rcases le_total 1 u with h | h
  · exact q.v_tail le_rfl h
  · exact (q.v_mono h).trans (le_add_of_nonneg_right (by have := positive (w 1); positivity))

theorem low_le (t : ℝ) : low w ≤ U (w t) := ciInf_le q.low_bdd t

theorem le_high (t : ℝ) : V (w t) ≤ high w := le_ciSup q.high_bdd t

theorem le_low (ht : 1 ≤ t) : U (w t)-10*energy (w t) ≤ low w :=
  le_ciInf (q.floor ht)

theorem low_limit : Tendsto (fun t => U (w t)) atTop (𝓝 (low w)) :=
  tendsto_atTop_ciInf (fun _ _ h => q.u_mono h) q.low_bdd

theorem high_limit : Tendsto (fun t => V (w t)) atTop (𝓝 (high w)) :=
  tendsto_atTop_ciSup (fun _ _ h => q.v_mono h) q.high_bdd

theorem r_limit : Tendsto (fun t => w t 0) atTop (𝓝 (finalR w)) := by
  have H := (q.low_limit.add q.high_limit).div_const 2
  exact H.congr' (Eventually.of_forall (fun t => by unfold U V; ring))

theorem d_limit : Tendsto (fun t => w t 1) atTop (𝓝 (finalD w)) := by
  have H := (q.high_limit.sub q.low_limit).div_const 2
  exact H.congr' (Eventually.of_forall (fun t => by unfold U V; ring))

theorem small_energy {ε : ℝ} (he : 0 < ε) (ht : 1+300/ε < t) : energy (w t) < ε := by
  have hb : 300 < (t-1)*ε := (div_lt_iff₀ he).mp (by linarith only [ht])
  have h : 0 < t-1 := by linarith only [ht,show 0 < 300/ε by positivity]
  exact lt_of_mul_lt_mul_left ((q.tail (by linarith only [h])).trans_lt hb) h.le

theorem energy_limit : Tendsto (fun t => energy (w t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop (1+300/ε)] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (positive _)]
  exact q.small_energy he ht

theorem fade {f : Point → ℝ} (bound : ∀ z, f z^2 ≤ 2*energy z) :
    Tendsto (fun t => f (w t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h : 0 < ε^2/2 := by positivity
  filter_upwards [q.energy_limit.eventually (gt_mem_nhds h)] with t ht
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> nlinarith only [bound (w t),ht,he]

theorem p_limit : Tendsto (fun t => p (w t)) atTop (𝓝 0) := q.fade small_p

theorem s_limit : Tendsto (fun t => s (w t)) atTop (𝓝 0) := q.fade small_s

theorem c_limit : Tendsto (fun t => w t 2) atTop (𝓝 0) := by
  apply q.fade (f := fun z => z 2)
  intro z
  unfold energy
  linarith only [sq_nonneg (z 2),sq_nonneg (z 3)]

theorem e_limit : Tendsto (fun t => w t 3) atTop (𝓝 0) := by
  apply q.fade (f := fun z => z 3)
  intro z
  unfold energy
  linarith only [sq_nonneg (z 2),sq_nonneg (z 3)]

end Shot

theorem continuous_low {α : Type*} [TopologicalSpace α] {I : Set α} {a : α → Path}
    (h : ∀ e ∈ I, ∃ d b, Shot d b (a e))
    (hc : ∀ t, ContinuousOn (fun e => a e t) I) :
    ContinuousOn (fun e => low (a e)) I := by
  have H : TendstoUniformlyOn (fun t e => U (a e t)) (fun e => low (a e)) atTop I := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε he
    filter_upwards [eventually_gt_atTop (1+300/(ε/10))] with t ht e he'
    obtain ⟨d,b,q⟩ := h e he'
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (q.low_le t))]
    have h₁ := q.small_energy (show 0 < ε/10 by positivity) ht
    have h₂ : 1 ≤ t := by linarith only [ht,show 0 < 300/(ε/10) by positivity]
    linarith only [h₁,q.le_low h₂]
  apply H.continuousOn
  apply Eventually.frequently
  apply Eventually.of_forall
  intro t
  exact ((continuous_apply 0).comp_continuousOn (hc t)).sub
    ((continuous_apply 1).comp_continuousOn (hc t))

end
end Chain.Tilt
