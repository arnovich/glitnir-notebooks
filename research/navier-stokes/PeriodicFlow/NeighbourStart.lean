import PeriodicFlow.ViscLoss

/-! A low-enstrophy time in the first half of a prescribed
backward interval. Only the kinetic energy identity is needed. -/
namespace PeriodicFlow
open Set MeasureTheory

theorem low_start {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T P c K : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (hp : 0 < P) (hc : 0 < c)
    (hk : 0 < K) (size : 4*mass Z^2 < c*K) (fit : K/P ≤ T) :
    ∃ s ∈ Icc (T - K/P) (T - K/(2*P)), viscRate (2^n) u s ≤ c*P/4 := by
  have ha := sub_nonneg.mpr fit
  have hb : T - K/(2*P) ≤ T := sub_le_self _ (by positivity)
  have length : T - K/(2*P) - (T - K/P) = K/(2*P) := by field_simp; ring
  have hab : T - K/P ≤ T - K/(2*P) := by
    rw [← sub_nonneg, length]
    positivity
  have ht := ha.trans (hab.trans hb)
  have cont := (visc_rate_cont cut).mono (Icc_subset_Icc ha hb)
  obtain ⟨s,mem,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) cont
  refine ⟨s,mem,?_⟩
  have mono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := viscRate (2^n) u s) (μ := volume))
    (cont.intervalIntegrable_of_Icc hab) (fun _ hx => low hx)
  rw [intervalIntegral.integral_const,smul_eq_mul,length] at mono
  have area := mono.trans (intervalIntegral.integral_mono_interval ha hab hb
    (ae_of_all _ fun r => visc_rate_nonneg _ _ _)
    ((visc_rate_cont cut).intervalIntegrable_of_Icc ht))
  have loss := visc_loss_bound cut data (by positivity) (right_mem_Icc.mpr ht)
  unfold viscLoss at loss
  by_contra! high
  have lower := mul_lt_mul_of_pos_left high (show 0 < K/(2*P) by positivity)
  have eq : K/(2*P) * (c*P/4) = c*K/8 := by field_simp; norm_num
  linarith only [lower,area,loss,size,eq]

end PeriodicFlow
