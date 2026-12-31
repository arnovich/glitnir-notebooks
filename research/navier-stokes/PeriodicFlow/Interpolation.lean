import PeriodicFlow.Residual

/-! Dissipation interpolates velocity and weighted mass even after
summing errors from different response orders with positive weights. -/
namespace PeriodicFlow
open Set

structure LowSeries (T : ℝ) (q v y : ℝ → ℝ) : Prop where
  size : ContinuousOn q (Icc 0 T)
  speed : ContinuousOn v (Icc 0 T)
  drag : ContinuousOn y (Icc 0 T)
  nonneg : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ q s ∧ 0 ≤ v s ∧ 0 ≤ y s
  interp : ∀ s ∈ Icc (0:ℝ) T, v s ^ 2 ≤ q s * y s

variable {T r : ℝ} {a b c d e f : ℝ → ℝ}

theorem LowSeries.scale (s : LowSeries T a b c) (hr : 0 ≤ r) :
    LowSeries T (fun t => r * a t) (fun t => r * b t) (fun t => r * c t) := by
  refine ⟨continuousOn_const.mul s.size, continuousOn_const.mul s.speed,
    continuousOn_const.mul s.drag, ?_, ?_⟩
  · intro t ht
    obtain ⟨u,v,w⟩ := s.nonneg t ht
    exact ⟨mul_nonneg hr u,mul_nonneg hr v,mul_nonneg hr w⟩
  intro t ht
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (s.interp t ht) (sq_nonneg r)).trans_eq (by ring)

theorem LowSeries.add (s : LowSeries T a b c) (u : LowSeries T d e f) :
    LowSeries T (fun t => a t + d t) (fun t => b t + e t) (fun t => c t + f t) := by
  refine ⟨s.size.add u.size, s.speed.add u.speed, s.drag.add u.drag, ?_, ?_⟩
  · intro t ht
    obtain ⟨ha,hb,hc⟩ := s.nonneg t ht
    obtain ⟨hd,he,hf⟩ := u.nonneg t ht
    exact ⟨add_nonneg ha hd,add_nonneg hb he,add_nonneg hc hf⟩
  intro t ht
  obtain ⟨ha,hb,hc⟩ := s.nonneg t ht
  obtain ⟨hd,he,hf⟩ := u.nonneg t ht
  have prod := mul_le_mul (s.interp t ht) (u.interp t ht) (sq_nonneg _) (mul_nonneg ha hc)
  have cross : 2 * b t * e t ≤ a t * f t + d t * c t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [prod, sq_nonneg (a t * f t - d t * c t)]
  linarith only [s.interp t ht,u.interp t ht,cross]

theorem low_modes {w : ℝ → Spectrum} (reg : Regular T w)
    (vel : Regular T (fun s => velocity frequency (w s)))
    (lap : Regular T (fun s k => frequency k ^ 2 • w s k)) :
    LowSeries T (fun s => mass (w s)) (fun s => mass (velocity frequency (w s)))
      (fun s => drag frequency (w s)) := by
  refine ⟨reg.total,vel.total,continuous_drag frequency w lap,
    fun _ _ => ⟨mass_nonneg _,mass_nonneg _,drag_nonneg _ _⟩,?_⟩
  intro s hs
  obtain ⟨_,bound⟩ := interpolate_modes frequency (w s) frequency_nonneg
    (reg.series s hs) (summable_drag frequency w lap s hs)
  have sq := pow_le_pow_left₀ (mass_nonneg _) bound 2
  rwa [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at sq

end PeriodicFlow
