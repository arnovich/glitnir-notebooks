import PeriodicFlow.CarrierPair

/-! The high-frequency mass pays for both directions together. -/
noncomputable section
namespace PeriodicFlow
open Set

def carrierMass (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) :=
  ∑ p ∈ (log_finite N).toFinset with h < frequency p, ‖velocity frequency (z t) p‖

variable {n : ℕ} {N T t h : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem carrier_cont (cut : LogCut N T Z z g) (h : ℝ) :
    ContinuousOn (carrierMass N z h) (Icc 0 T) :=
  continuousOn_finsetSum _ fun p _ => (cut.path.vel.cont p).norm

theorem carrier_size (cut : LogCut N T Z z g) (ht : t ∈ Icc (0:ℝ) T) (h : ℝ) :
    carrierMass N z h t ≤ logSize z t :=
  (cut.path.vel.series t ht).sum_le_tsum _ (fun _ _ => norm_nonneg _)

private theorem carrier_row (cut : LogCut N T Z z g) (ht : t ∈ Icc (0:ℝ) T)
    (h : ℝ) (k : RefGrid) :
    (∑ q ∈ (log_finite N).toFinset, carrierWeight (velocity frequency (z t)) h (k-q)) ≤
      carrierMass N z h t := by
  let S := (log_finite N).toFinset
  let W := carrierWeight (velocity frequency (z t)) h
  have off (p : RefGrid) (hp : p ∉ S) : W p = 0 := by
    have out := lt_of_not_ge (fun a : frequency p ≤ N => hp ((log_finite N).mem_toFinset.mpr a))
    simp [W,carrierWeight,velocity,cut.support t ht p out]
  have summ : Summable W := summable_of_ne_finset_zero off
  have move := (Equiv.subLeft k).summable_iff.mpr summ
  have nn (p : RefGrid) : 0 ≤ W p := by unfold W carrierWeight; split <;> positivity
  refine (move.sum_le_tsum S (fun p _ => nn _)).trans_eq ?_
  rw [(Equiv.subLeft k).tsum_eq W,tsum_eq_sum off,carrierMass,Finset.sum_filter]
  rfl

theorem carrier_rate (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 ≤ h) :
    2*h * (farFlow (2^n) z h t + 2 * directionRate (-1) (2^n) z h t) ≤
      carrierMass (2^n) z h t * residenceViscosity (2^n) z t := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (z t)
  let A := carrierPair v h
  let B := fun k q => carrierWeight v h (k-q) * carrierEnergy v k
  have phys := cut.physical data (by positivity) t ht
  have pair (k q : RefGrid) : 2*h*(A k q + A q k) ≤ B k q + B q k := by
    unfold B
    rw [carrier_even phys.real h k q,← mul_add]
    exact carrier_pair phys hh k q
  have pay := Finset.sum_le_sum (s := S) fun k _ =>
    Finset.sum_le_sum (s := S) fun q _ => pair k q
  have swap (f : RefGrid → RefGrid → ℝ) :
      (∑ k ∈ S, ∑ q ∈ S, f q k) = ∑ k ∈ S, ∑ q ∈ S, f k q := Finset.sum_comm
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,swap A,swap B] at pay
  have total : (∑ k ∈ S, ∑ q ∈ S, B k q) ≤
      carrierMass (2^n) z h t * residenceViscosity (2^n) z t := by
    unfold residenceViscosity B
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (carrier_row cut ht h k) (by unfold carrierEnergy; positivity)
  have expand : farFlow (2^n) z h t + 2 * directionRate (-1) (2^n) z h t =
      ∑ k ∈ S, ∑ q ∈ S, A k q := by
    have pos (x : ℝ) : x + 2 * max (-1*x) 0 = |x| := by
      rw [neg_one_mul]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos hx]; ring
      rw [max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx]; ring
    unfold farFlow directionRate
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold A carrierPair
    split
    · exact pos _
    · rfl
  rw [expand]
  linarith only [pay,total]

end PeriodicFlow
