import PeriodicFlow.FarBound

/-! Orient every retained pair from the smaller radius to the larger one.
Take the positive and negative parts before summing pairs or integrating. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory
open scoped InnerProductSpace

def directionRate (s N : ℝ) (z : ℝ → Spectrum) (h r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    ∑ q ∈ (log_finite N).toFinset with h < frequency q ∧ h < frequency k - frequency q,
      max (s * ((frequency k ^ 2 - frequency q ^ 2) *
        triExchange (velocity frequency (z r)) k q)) 0

def directionWork (s N : ℝ) (z : ℝ → Spectrum) (h T : ℝ) :=
  ∫ r in (0:ℝ)..T, directionRate s N z h r

abbrev forwardWork := directionWork 1
abbrev backwardWork := directionWork (-1)

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem direction_nonneg (s N : ℝ) (z : ℝ → Spectrum) (h : ℝ) (ht : 0 ≤ T) :
    0 ≤ directionWork s N z h T :=
  intervalIntegral.integral_nonneg ht fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem direction_cont (cut : LogCut N T Z z g) (h s : ℝ) :
    ContinuousOn (directionRate s N z h) (Icc 0 T) := by
  let v := fun r => velocity frequency (z r)
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 T) := cut.path.vel.cont k
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => ?_
  have work : ContinuousOn (fun r => Complex.I * ⟪refVector k, v r (k-q)⟫_ℂ *
      ⟪v r k, v r q⟫_ℂ) (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
  exact (continuousOn_const.mul (continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn work).neg)).sup continuousOn_const

theorem reverse_split (cut : LogCut N T Z z g) (ht : 0 ≤ T) (h : ℝ) :
    farWork N z h T = forwardWork N z h T - backwardWork N z h T := by
  have split (a : ℝ) : a = max (1*a) 0 - max (-1*a) 0 := by
    rcases le_total a 0 with ha | ha
    · simp [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha)]
    · simp [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
  unfold farWork forwardWork backwardWork directionWork
  rw [← intervalIntegral.integral_sub
    ((direction_cont cut h 1).intervalIntegrable_of_Icc ht)
    ((direction_cont cut h (-1)).intervalIntegrable_of_Icc ht)]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [farFlow,directionRate]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => split _

end PeriodicFlow
