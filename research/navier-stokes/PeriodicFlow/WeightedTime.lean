import PeriodicFlow.WeightedCriterion

/-! Under failure, high weighted cost occurs on intervals ending strictly
before the first obstruction. Their duration tends to zero, since all
crossing times approach that same obstruction from below. -/
noncomputable section
namespace PeriodicFlow
open Filter Set

/-- Only interpreted as a time under a finite failure hypothesis. -/
def firstObstruction (Z : Spectrum) := sSup {t : ℝ | LogRegular Z t}

variable {Z : Spectrum} {T A δ ε : ℝ} {z g : ℕ → ℝ → Spectrum}

/-- A uniform continuation test for all prefixes below half the index. -/
private theorem before_obstruction (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ T → logBudget (z n) t ≤ (n:ℝ)/2 →
      LogRegular Z t := by
  let R := mass Z + 1
  have hr := add_pos_of_nonneg_of_pos (mass_nonneg Z) zero_lt_one
  have big := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop R
  filter_upwards [big, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*Real.log R + 2),
    eventually_gt_atTop (0:ℕ)] with n large wide hn
  intro t ht last low
  by_contra fail
  have cmp := log_obstruction data ht hr (le_add_of_nonneg_right zero_le_one) large fail
  rw [gal_budget_eq data (by positivity) ht.le ((cuts n).shorten last),
    Real.log_div (by positivity) hr.ne',Real.log_pow] at cmp
  have half : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  unfold R at wide
  linarith only [cmp,wide,low,pos,mul_le_mul_of_nonneg_left half pos.le,
    show (0:ℝ) ≤ 2*(mass Z + 1)/2^n by positivity]

variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)

include cuts data ht fail

/-- The first obstruction depends only on the initial datum. -/
theorem first_obstruction_spec :
    0 < firstObstruction Z ∧ firstObstruction Z ≤ T ∧
      ∀ t : ℝ, LogRegular Z t ↔ t < firstObstruction Z := by
  let U := {t : ℝ | LogRegular Z t}
  have bound : ∀ t ∈ U, t ≤ T := by
    rintro t ⟨S,hs,v,p,slab⟩
    exact le_of_not_gt fun h => fail ⟨S,h.trans hs,v,p,slab⟩
  have bdd : BddAbove U := ⟨T,fun {t} h => bound t h⟩
  obtain ⟨n,⟨s,t,hs,st,last,left,_⟩,early,hn⟩ :=
    ((visc_cross cuts data ht fail).and ((before_obstruction cuts data).and
      (eventually_gt_atTop (0:ℕ)))).exists
  have pos : 0 < s := by
    refine hs.lt_of_ne fun h => ?_
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [← h,logBudget,intervalIntegral.integral_same] at left
    linarith only [hp,left]
  have mem : s ∈ U := early s pos (st.trans last) left.le
  have ne : U.Nonempty := ⟨s,mem⟩
  refine ⟨pos.trans_le (le_csSup bdd mem), csSup_le ne bound, fun u => ⟨?_,?_⟩⟩
  · rintro ⟨S,hs',v,p,slab⟩
    obtain ⟨w,uw,ws⟩ := exists_between hs'
    have hw : w ∈ U := ⟨S,ws,v,p,slab⟩
    exact uw.trans_le (le_csSup bdd hw)
  intro low
  obtain ⟨w,⟨S,hs',v,p,slab⟩,uw⟩ := exists_lt_of_lt_csSup ne low
  exact ⟨S,uw.trans hs',v,p,slab⟩

/-- Every time at a fixed positive fraction of the index in this range
localizes, including arbitrary choices of crossing endpoints. -/
theorem weighted_time (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, (n:ℝ)/256 ≤ logBudget (z n) t →
      logBudget (z n) t ≤ (n:ℝ)/2 → t ∈ Ioo (firstObstruction Z - δ) (firstObstruction Z) := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨u,hu,low⟩ := exists_between (max_lt pos (sub_lt_self _ hd))
  have start := (le_max_left _ _).trans_lt hu
  have before := (le_max_right _ _).trans_lt hu
  obtain ⟨K,bound⟩ := ((spec _).mpr low).bounded data start
  have big := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K
  filter_upwards [before_obstruction cuts data,big,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (256*K)] with n early high wide
  intro t mem lower upper
  have after : u < t := by
    by_contra! h
    have chk := (cuts n).shorten (low.le.trans last)
    have cap := (bound _ high).2
    rw [gal_budget_eq data (by positivity) start.le chk] at cap
    linarith only [weighted_budget_mono chk ⟨mem.1,h⟩,cap,lower,wide]
  exact ⟨before.trans after,(spec t).mp (early t (start.trans after) mem.2 upper)⟩

/-- The excess over the exponential threshold already has superquadratic
weighted cost on an arbitrarily short crossing before the first obstruction. -/
theorem weighted_localized (ha : 0 ≤ A) (hd : 0 < δ) (he : 0 < ε) (H K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ s t : ℝ, 0 ≤ s ∧ firstObstruction Z - δ < s ∧ s ≤ t ∧
      t < firstObstruction Z ∧ t - s < δ ∧
      logBudget (z n) s = (n:ℝ)/256 ∧ logBudget (z n) t = (n:ℝ)/128 ∧
      viscLoss (2^n) (z n) t - viscLoss (2^n) (z n) s ≤ ε ∧
      K * (n:ℝ)^2 < ∫ r in s..t, max 0
        (Real.exp (triPrefix (2^n) (z n) A r) - Real.exp H * ((n:ℝ)+1)^2) *
          viscRate (2^n) (z n) r := by
  filter_upwards [weighted_time cuts data ht fail hd,
    weighted_concentration cuts data ht fail ha he H K] with n loc cross
  obtain ⟨s,t,hs,st,last,left,right,loss,high⟩ := cross
  have hn := Nat.cast_nonneg (α := ℝ) n
  have a := (loc s ⟨hs,st.trans last⟩ left.ge (by linarith only [left,hn])).1
  have b := (loc t ⟨hs.trans st,last⟩ (by linarith only [right,hn])
    (by linarith only [right,hn])).2
  exact ⟨s,t,hs,a,st,b,by linarith only [a,b],left,right,loss,high⟩

end PeriodicFlow
