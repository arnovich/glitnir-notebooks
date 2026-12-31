import HalfOrbit.GreenIntegral
import HalfOrbit.Spacing

/-!
# The Green integral remains positive through a half period

A homogeneous solution starting at zero can later change sign. The
positive interval is long enough to make its weighted area strictly
larger than the cost of the whole remaining interval. This proof works
in either time direction by application to the reflected coefficients.
-/

noncomputable section
namespace HalfOrbit
open Real Set intervalIntegral

/-- Positive weighted response for the secant oscillator. -/
theorem green_pos {a b : ℝ} {H P A C v : ℝ → ℝ} (hab : a < b) (hlen : b - a ≤ Real.pi)
    (hH : ContinuousOn H (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (dH : ∀ t ∈ Ioo a b, HasDerivAt H (P t) t)
    (dP : ∀ t ∈ Ioo a b, HasDerivAt P (-(A t * H t)) t)
    (h0 : H a = 0) (hp : 0 < P a)
    (lo : ∀ t ∈ Icc a b, -(1:ℝ)/16 ≤ A t)
    (hi : ∀ t ∈ Icc a b, A t ≤ 3 * C t / 2)
    (cpos : ∀ t ∈ Icc a b, 0 < C t)
    (cle : ∀ t ∈ Icc a b, C t ≤ 2)
    (Amax : ∀ t ∈ Icc a b, A t ≤ 1 + v t)
    (v0 : ∀ t ∈ Icc a b, 0 ≤ v t)
    (v2 : ∀ t ∈ Icc a b, v t ≤ 2)
    (vint : (∫ t in a..b, v t) ≤ 2 / Real.sqrt 3) : 0 < ∫ t in a..b, C t * H t := by
  have osc : Green.Arc H P A a b :=
    ⟨hH,hP,dH,dP,lo,fun t ht => by linarith [hi t ht,cle t ht]⟩
  have cc : ContinuousOn (fun t => C t * H t) (Icc a b) := hC.mul hH
  rcases osc.first h0 hp with pos | ⟨c,hc,hz,pos⟩
  · exact intervalIntegral_pos_of_pos_on (cc.intervalIntegrable_of_Icc hab.le)
      (fun t ht => mul_pos (cpos t (Ioo_subset_Icc_self ht)) (pos t (Ioo_subset_Ioc_self ht))) hab
  have left := osc.restrict le_rfl hc.2
  have right := osc.restrict hc.1.le le_rfl
  have hn := left.end_slope hc.1 (by linarith [hc.2]) hz pos
  have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.le
  have budget : (∫ t in a..c, v t) ≤ 2 / √3 := by
    rw [← integral_add_adjacent_intervals ((hv.mono hl).intervalIntegrable_of_Icc hc.1.le)
      ((hv.mono hr).intervalIntegrable_of_Icc hc.2)] at vint
    exact (le_add_of_nonneg_right (integral_nonneg hc.2 (fun t ht => v0 t (hr ht)))).trans vint
  have space := zero_spacing (A := A) hc.1 left.cH left.cP (hv.mono hl) left.dH
    (fun t ht => by simpa only [neg_mul] using left.dP t ht)
    (fun t ht => Amax t (hl (Ioo_subset_Icc_self ht)))
    (fun t ht => ⟨v0 t (hl (Ioo_subset_Icc_self ht)),v2 t (hl (Ioo_subset_Icc_self ht))⟩)
    budget h0 hz hp hn pos
  have gain := left.gain hc.1.le h0 hz pos (hA.mono hl) (hC.mono hl)
    (fun t ht => hi t (hl ht))
  have cost := right.cost hc.2 hz hn (by linarith [pi_lt_d4]) (hC.mono hr)
    (fun t ht => cle t (hr ht))
  rw [← integral_add_adjacent_intervals ((cc.mono hl).intervalIntegrable_of_Icc hc.1.le)
    ((cc.mono hr).intervalIntegrable_of_Icc hc.2)]
  exact (left.balance h0 hp hz hn pos space hc.2 hlen).trans_le (add_le_add gain cost)

end HalfOrbit
