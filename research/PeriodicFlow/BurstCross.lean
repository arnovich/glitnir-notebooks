import PeriodicFlow.NeighbourEndpoint

/-! Extract a complete rise in enstrophy from the terminal concentration.
Choose the first upper hit and then the last lower hit before it. This
works for continuous paths with repeated oscillations. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem burst_level {D : ℝ → ℝ} {a s t : ℝ} (cont : ContinuousOn D (Icc s t))
    (st : s ≤ t) (low : D s ≤ a) (high : a ≤ D t) :
    IsCompact (Icc s t ∩ D ⁻¹' {a}) ∧ (Icc s t ∩ D ⁻¹' {a}).Nonempty := by
  obtain ⟨x,mem,hit⟩ := intermediate_value_Icc st cont ⟨low,high⟩
  exact ⟨isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left,
    x,mem,hit⟩

theorem burst_cross {D : ℝ → ℝ} {a s t : ℝ} (cont : ContinuousOn D (Icc s t))
    (st : s ≤ t) (ha : 0 < a) (low : D s ≤ a/2) (high : a ≤ D t) :
    ∃ r v : ℝ, s ≤ r ∧ r < v ∧ v ≤ t ∧ D r = a/2 ∧ D v = a ∧
      ∀ x ∈ Icc r v, a/2 ≤ D x ∧ D x ≤ a := by
  have half := half_lt_self ha
  obtain ⟨upper,hu⟩ := burst_level cont st (low.trans half.le) high
  obtain ⟨v,first⟩ := upper.exists_isLeast hu
  have sv := first.1.1.1
  have vt := first.1.1.2
  have top : D v = a := first.1.2
  have cv := cont.mono (Icc_subset_Icc le_rfl vt)
  obtain ⟨lower,hl⟩ := burst_level cv sv low (half.le.trans_eq top.symm)
  obtain ⟨r,last⟩ := lower.exists_isGreatest hl
  have base : D r = a/2 := last.1.2
  have rv := last.1.1.2.lt_of_ne (fun h => half.ne (base.symm.trans ((congrArg D h).trans top)))
  refine ⟨r,v,last.1.1.1,rv,vt,base,top,?_⟩
  intro x mem
  have sx := last.1.1.1.trans mem.1
  constructor
  · by_contra! h
    obtain ⟨y,hy,hit⟩ := intermediate_value_Icc mem.2
      (cv.mono (Icc_subset_Icc sx le_rfl)) ⟨h.le,half.le.trans_eq top.symm⟩
    have xr := hy.1.trans (last.2 ⟨⟨sx.trans hy.1,hy.2⟩,hit⟩)
    exact h.ne ((congrArg D (le_antisymm xr mem.1)).trans base)
  · by_contra! h
    obtain ⟨y,hy,hit⟩ := intermediate_value_Icc sx
      (cv.mono (Icc_subset_Icc le_rfl mem.2)) ⟨low.trans half.le,h.le⟩
    have vx := (first.2 ⟨⟨hy.1,hy.2.trans (mem.2.trans vt)⟩,hit⟩).trans hy.2
    exact h.ne' ((congrArg D (le_antisymm mem.2 vx)).trans top)

/-- The enstrophy must double through levels proportional to the full
drain on infinitely many cutoffs within the last K/P time units. -/
theorem first_burst_cross {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (cubic : CubicBarrier)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let D := viscRate (2^n) (u n)
      0 < P ∧ K/P ≤ firstObstruction Z ∧
        ∃ r v : ℝ, firstObstruction Z - K/P ≤ r ∧ r < v ∧ v ≤ firstObstruction Z ∧
          D r = c*P/2 ∧ D v = c*P ∧ ∀ x ∈ Icc r v, c*P/2 ≤ D x ∧ D x ≤ c*P := by
  obtain ⟨c,hc,often⟩ := first_joint_window cuts data ht fail cubic bad
  obtain ⟨time,last,_⟩ := first_obstruction_spec cuts data ht fail
  let K := (4*mass Z^2+1)/c
  have hk : 0 < K := by unfold K; positivity
  have size : 4*mass Z^2 < c*K := by
    unfold K
    rw [mul_div_cancel₀ _ hc.ne']
    linarith
  have fits := first_drain_large cuts data ht fail (K/firstObstruction Z)
  have scale := first_drain_large cuts data ht fail (2/K)
  refine ⟨c,K,hc,hk,(often.and_eventually (fits.and scale)).mono ?_⟩
  rintro i ⟨⟨pos,_,many⟩,room,wide⟩
  let τ := firstObstruction Z
  let P := farDrain (2^i) (u i) τ
  have hp : 0 < P := pos
  have cut := (cuts i).shorten last
  have fit : K/P ≤ τ := (div_le_iff₀' hp).mpr ((div_le_iff₀ time).mp room)
  obtain ⟨s,early,low⟩ := low_start cut data hp hc hk size fit
  obtain ⟨t,late,high,_⟩ := nonempty_of_measureReal_ne_zero
    (((show 0 < P⁻¹ ^ 2 / 2 by positivity).trans_le many).ne')
  have st : s ≤ t := by
    refine early.2.trans (le_trans (sub_le_sub_left ?_ τ) late.1)
    change P⁻¹ ^ 2 ≤ K/(2*P)
    have k : 2 ≤ K*P := (div_le_iff₀' hk).mp wide
    field_simp
    linarith only [k]
  have cont := (visc_rate_cont cut).mono (Icc_subset_Icc ((sub_nonneg.mpr fit).trans early.1) late.2)
  have half : viscRate (2^i) (u i) s ≤ c*P/2 := by linarith only [low,mul_pos hc hp]
  obtain ⟨r,v,sr,rv,vt,hit₁,hit₂,band⟩ := burst_cross cont st (mul_pos hc hp) half high
  exact ⟨hp,fit,r,v,early.1.trans sr,rv,vt.trans late.2,hit₁,hit₂,band⟩

end PeriodicFlow
