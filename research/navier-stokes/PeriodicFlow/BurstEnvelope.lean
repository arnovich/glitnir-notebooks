import PeriodicFlow.BurstExcess

/-! The maximum over the tested octaves and a constant floor is the
least admissible cover. It gives a criterion in terms of the solution
coefficients alone, with no auxiliary function to choose. -/
noncomputable section
namespace PeriodicFlow
open Filter Set

private def octavePrefix (N : ℝ) (u : ℝ → Spectrum) (L : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => octaveFloor
  | m+1 => fun r => max (octavePrefix N u L m r)
      (criticalBand N (2^m*L) (2*(2^m*L)) u r)

private theorem prefix_le (N : ℝ) (u : ℝ → Spectrum) (L r x : ℝ) (m : ℕ) :
    octavePrefix N u L m r ≤ x ↔ octaveFloor ≤ x ∧
      ∀ j : ℕ, j < m → criticalBand N (2^j*L) (2*(2^j*L)) u r ≤ x := by
  induction m with
  | zero => simp [octavePrefix]
  | succ m ih =>
      rw [octavePrefix, max_le_iff, ih]
      constructor
      · rintro ⟨⟨base,all⟩,last⟩
        refine ⟨base,fun j hj => ?_⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
        · exact last
        · exact all j lt
      · rintro ⟨base,all⟩
        exact ⟨⟨base,fun j hj => all j (by omega)⟩,all m (by omega)⟩

private theorem octave_end {L : ℝ} (hl : 0 < L) (H : ℝ) :
    ∃ m : ℕ, H ≤ 2^m*L := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (H/L) (by norm_num : (1:ℝ) < 2)
  exact ⟨m,((div_lt_iff₀ hl).mp hm).le⟩

/-- At time r take the maximum of the floor and the masses on all
octaves with left endpoint 2^j L < H. For L ≤ 0 use the floor. -/
def octavePeak (N : ℝ) (u : ℝ → Spectrum) (L H : ℝ) : ℝ → ℝ :=
  if hl : 0 < L then octavePrefix N u L (Nat.find (octave_end hl H))
  else fun _ => octaveFloor

/-- Exactly the tested octaves, including the empty grid when H ≤ L. -/
def octaveGrid (L H : ℝ) : Finset ℕ :=
  if hl : 0 < L then Finset.range (Nat.find (octave_end hl H)) else ∅

theorem octave_grid_mem {L H : ℝ} (hl : 0 < L) (j : ℕ) :
    j ∈ octaveGrid L H ↔ 2^j*L < H := by
  rw [octaveGrid, dite_eq_left hl, Finset.mem_range]
  refine ⟨fun hj => lt_of_not_ge (Nat.find_min (octave_end hl H) hj), ?_⟩
  intro small
  by_contra! h
  exact small.not_ge ((Nat.find_spec (octave_end hl H)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) hl.le))

theorem octave_peak_attained {L H : ℝ} (hl : 0 < L) (N : ℝ) (u : ℝ → Spectrum) (r : ℝ) :
    octavePeak N u L H r = octaveFloor ∨
    ∃ j ∈ octaveGrid L H, octavePeak N u L H r =
      criticalBand N (2^j*L) (2*(2^j*L)) u r := by
  rw [octavePeak, octaveGrid, dite_eq_left hl, dite_eq_left hl]
  generalize Nat.find (octave_end hl H) = m
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
      simp only [octavePrefix]
      rcases le_total (criticalBand N (2^m*L) (2*(2^m*L)) u r)
        (octavePrefix N u L m r) with prev | last
      · rw [max_eq_left prev]
        exact ih.imp_right fun ⟨j,hj,h⟩ => ⟨j,Finset.range_mono (Nat.le_succ m) hj,h⟩
      · exact Or.inr ⟨m,Finset.mem_range.mpr (Nat.lt_succ_self m),max_eq_right last⟩

theorem octave_peak_spec {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T L H s t : ℝ}
    (cut : LogCut (2^n) T Z u f) (hl : 0 < L) (hs : 0 ≤ s) (ht : t ≤ T) :
    OctaveCover (2^n) u L H s t (octavePeak (2^n) u L H) ∧
    ∀ B, OctaveCover (2^n) u L H s t B →
      ∀ r ∈ Icc s t, octavePeak (2^n) u L H r ≤ B r := by
  rw [octavePeak, dite_eq_left hl]
  let m := Nat.find (octave_end hl H)
  have last : H ≤ 2^m*L := Nat.find_spec (octave_end hl H)
  have before (j : ℕ) (hj : 2^j*L < H) : j < m := by
    by_contra! h
    exact hj.not_ge (last.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) hl.le))
  have cont (i : ℕ) : ContinuousOn (octavePrefix (2^n) u L i) (Icc s t) := by
    induction i with
    | zero => exact continuousOn_const
    | succ i ih =>
      rw [octavePrefix]
      exact ih.sup ((critical_band_cont cut _ _).mono (Icc_subset_Icc hs ht))
  have cover (r : ℝ) := (prefix_le (2^n) u L r (octavePrefix (2^n) u L m r) m).mp le_rfl
  refine ⟨⟨cont m,fun r _ => (cover r).1,
    fun r _ j hj => (cover r).2 j (before j hj)⟩,?_⟩
  rintro B ⟨_,base,all⟩ r hr
  refine (prefix_le _ _ _ _ _ _).mpr ⟨base r hr,fun j hj => all r hr j ?_⟩
  exact lt_of_not_ge (Nat.find_min (octave_end hl H) hj)

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

theorem first_peak_excess (cubic : CubicBarrier) (surplus : BurstSurplusRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b c K : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < K ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let B := octavePeak (2^n) (u n) (a * Real.sqrt P) (b*P)
      0 < P ∧ K/P ≤ firstObstruction Z ∧
      c*P < octaveExcess (2^n) (u n) B (firstObstruction Z - K/P) (firstObstruction Z) := by
  obtain ⟨a,b,c,K,ha,hb,hc,hK,often⟩ :=
    first_budget_excess cuts data ht fail cubic surplus bad
  have last := (first_obstruction_spec cuts data ht fail).2.1
  refine ⟨a,b,c,K,ha,hb,hc,hK,often.mono ?_⟩
  rintro n ⟨pos,fit,excess⟩
  refine ⟨pos,fit,excess _ ?_⟩
  exact (octave_peak_spec (cuts n) (mul_pos ha (Real.sqrt_pos.mpr pos))
    (sub_nonneg.mpr fit) last).1

theorem first_transfer_of_peak_excess (cubic : CubicBarrier) (surplus : BurstSurplusRule)
    (quiet : ∀ a b K : ℝ, 0 < a → 0 < b → 0 < K →
    Tendsto (fun n : ℕ =>
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let B := octavePeak (2^n) (u n) (a * Real.sqrt P) (b*P)
      octaveExcess (2^n) (u n) B (firstObstruction Z - K/P) (firstObstruction Z) / P)
      atTop (nhds 0)) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨a,b,c,K,ha,hb,hc,hK,often⟩ :=
    first_peak_excess cuts data ht fail cubic surplus bad
  obtain ⟨n,⟨pos,_,excess⟩,small⟩ :=
    (often.and_eventually ((quiet a b K ha hb hK).eventually_lt_const hc)).exists
  exact excess.not_ge ((div_lt_iff₀ pos).mp small).le

end PeriodicFlow
