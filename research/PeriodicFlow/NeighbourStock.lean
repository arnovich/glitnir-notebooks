import PeriodicFlow.NeighbourAdaptive
import PeriodicFlow.NeighbourBalance
import PeriodicFlow.NeighbourBound
import PeriodicFlow.NeighbourRule

/-! Integrate the neighbouring-exchange bound. Each cutoff uses one
fixed weight and one fixed mask for the whole interval of observation. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def jumpWork (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (h η t : ℝ) :=
  ∫ r in (0:ℝ)..t, jumpRate N u w h η r

def bandLoss (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, bandDiss N u w r

variable {N T t h d η : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}

theorem band_loss_nonneg (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (ht : 0 ≤ t) :
    0 ≤ bandLoss N u w t :=
  intervalIntegral.integral_nonneg ht fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity

private theorem neighbour_point (rule : NeighbourRule)
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ h) (w : RefGrid → ℝ) (hw : BandWeight w)
    (cap : ∀ q, w q ≤ frequency q) (hd : 0 < d) (he : 0 ≤ η) (he1 : η ≤ 1)
    (price : 4800*η*mass Z^2 ≤ d^2) :
    d * (triFlow N u (fun k => w k ^ 2) t - jumpRate N u w h η t -
      2*d*bandDiss N u w t) ≤ 10000*h^3*mass Z^2 * viscRate N u t := by
  have hn' := zero_le_one.trans hh
  have hp : 0 ≤ bandDiss N u w t := Finset.sum_nonneg fun _ _ => by positivity
  have hv := visc_rate_nonneg N u t
  have energy : logKinetic N Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  have a := neighbour_bound cut data hn ht hh w hw
  have b := adaptive_bound cut data hn ht hh w hw cap he he1
  have key := rule d (bandDiss N u w t) (h^3*mass Z^2*viscRate N u t)
    (triFlow N u (fun k => w k ^ 2) t - skipRate N u w h t)
    (skipRate N u w h t - jumpRate N u w h η t)
    hd hp (by positivity)
    (a.trans (by
      linarith only [mul_le_mul_of_nonneg_right energy
        (show 0 ≤ h^3*viscRate N u t*bandDiss N u w t by positivity)]))
    (b.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4800*η)).trans price)
      (sq_nonneg _)))
  linarith only [key]

/-- The error for a short observation interval depends only on the kinetic
loss during that interval. Both transfer and weighted loss are increments. -/
theorem neighbour_interval_loss (rule : NeighbourRule)
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hh : 1 ≤ h) (w : RefGrid → ℝ) (hw : BandWeight w)
    (cap : ∀ q, w q ≤ frequency q) (hd : 0 < d) (he : 0 ≤ η) (he1 : η ≤ 1)
    (price : 4800*η*mass Z^2 ≤ d^2) :
    d * bandStock N u w t ≤ d * bandStock N u w s +
      2*d*((jumpWork N u w h η t - jumpWork N u w h η s) -
        (1-2*d)*(bandLoss N u w t - bandLoss N u w s)) +
        20000*h^3*mass Z^2*(viscLoss N u t - viscLoss N u s) := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have a := ((band_flow_cont cut w).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have b := ((jump_rate_cont cut w h η).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have p := ((band_diss_cont cut w).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have v := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have cost := intervalIntegral.integral_mono_on st
    (((a.sub b).sub (p.const_mul (2*d))).const_mul d)
    (v.const_mul (10000*h^3*mass Z^2))
    (fun _ hr => neighbour_point rule cut data hn (sub hr) hh w hw cap hd he he1 price)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (a.sub b) (p.const_mul _),
    intervalIntegral.integral_sub a b, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at cost
  have balance := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st
    ((band_stock_cont cut w).mono sub)
    (fun r hr => band_stock_deriv cut ⟨hs.trans_lt hr.1, hr.2.trans_le ht⟩ w)
    ((a.sub p).const_mul 2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub a p] at balance
  have diff {g : ℝ → ℝ} (c : ContinuousOn g (Icc 0 T)) :
      (∫ r in (0:ℝ)..t, g r) - (∫ r in (0:ℝ)..s, g r) = ∫ r in s..t, g r :=
    intervalIntegral.integral_interval_sub_left
      ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
      ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)
  unfold jumpWork bandLoss
  rw [diff (jump_rate_cont cut w h η), diff (band_diss_cont cut w), visc_loss_eq cut hs st ht]
  linarith only [cost, congrArg (fun x => d * x) balance]

/-- Uniform interval estimate using the initial energy budget. -/
theorem neighbour_interval (rule : NeighbourRule)
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hh : 1 ≤ h) (w : RefGrid → ℝ) (hw : BandWeight w)
    (cap : ∀ q, w q ≤ frequency q) (hd : 0 < d) (he : 0 ≤ η) (he1 : η ≤ 1)
    (price : 4800*η*mass Z^2 ≤ d^2) :
    d * bandStock N u w t ≤ d * bandStock N u w s +
      2*d*((jumpWork N u w h η t - jumpWork N u w h η s) -
        (1-2*d)*(bandLoss N u w t - bandLoss N u w s)) + 10000*h^3*mass Z^4 := by
  have hn' := zero_le_one.trans hh
  have bound : 2 * (viscLoss N u t - viscLoss N u s) ≤ mass Z^2 := by
    have nonneg : 0 ≤ viscLoss N u s :=
      intervalIntegral.integral_nonneg hs fun _ _ => visc_rate_nonneg _ _ _
    linarith only [nonneg, visc_loss_bound cut data hn ⟨hs.trans st, ht⟩]
  refine (neighbour_interval_loss rule cut data hn hs st ht hh w hw cap hd he he1 price).trans
    (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ h^3*mass Z^2 by positivity)]

/-- A signed estimate, uniform in the choice of radial weight. The last
term accounts for small sources and jumps of size at most h. -/
theorem neighbour_stock (rule : NeighbourRule)
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ h) (w : RefGrid → ℝ) (hw : BandWeight w)
    (cap : ∀ q, w q ≤ frequency q) (hd : 0 < d) (he : 0 ≤ η) (he1 : η ≤ 1)
    (price : 4800*η*mass Z^2 ≤ d^2) :
    d * bandStock N u w t ≤ d * bandStock N u w 0 +
      2*d*(jumpWork N u w h η t - (1-2*d)*bandLoss N u w t) + 10000*h^3*mass Z^4 := by
  simpa only [jumpWork, bandLoss, intervalIntegral.integral_same, sub_zero] using
    neighbour_interval rule cut data hn le_rfl ht.1 ht.2 hh w hw cap hd he he1 price

end PeriodicFlow
