import OneBitLimits.Prefix

/-! # One measurement and two continuations

False denotes no step and true denotes the step. The two time schedules
agree strictly before T, so the state at T can be computed using either
schedule. All four runs are included, even on a wrong decision.
-/

namespace OneBitLimits
open MissingBit Set
noncomputable section

/-- Two schedules fixed before learning the hidden bit, with their four trajectories. -/
structure Trial (p : Plant) (x₀ : State) (α τ T : ℝ) where
  init : Initial x₀
  amp : α ∈ Icc (1881 / 2000) (101 / 100)
  arrival : τ ∈ Icc 1 2
  time : T ∈ horizon
  v : Bool → ℝ → ℝ
  sched : ∀ i, Schedule (v i)
  same : EqOn (v false) (v true) (Ico 0 T)
  x : Bool → Bool → ℝ → State
  sol : ∀ b i, Run p (load α τ b) (fixed (v i)) x₀ (x b i)

variable {p : Plant} {x₀ : State} {α τ T : ℝ}

/-- The original model supplies all four runs for any such schedules. -/
theorem trial_exists (p : Plant) (hi : Initial x₀)
    (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (ht : τ ∈ Icc 1 2)
    (hT : T ∈ horizon) (v : Bool → ℝ → ℝ) (hv : ∀ i, Schedule (v i))
    (hs : EqOn (v false) (v true) (Ico 0 T)) :
    ∃ P : Trial p x₀ α τ T, P.v = v := by
  have runs : ∀ b i, ∃ x, Run p (load α τ b) (fixed (v i)) x₀ x := by
    intro b i
    obtain ⟨x, hx, _⟩ := well_posed p (demand_load ha τ b) (hv i).policy hi
    exact ⟨x, hx⟩
  choose x h using runs
  exact ⟨⟨hi, ha, ht, hT, v, hv, hs, x, h⟩, rfl⟩

/-- A low reading chooses the loaded branch. A tie also goes to that branch. -/
def cutoff (θ r : ℝ) : Bool := decide (r ≤ θ)

namespace Trial

variable (P : Trial p x₀ α τ T) {δ s u θ : ℝ} {choose : ℝ → Bool}

def reading (b : Bool) : ℝ := P.x b false T 3

def gap : ℝ := P.reading false - P.reading true

def midpoint : ℝ := (P.reading false + P.reading true) / 2

/-- No branch choice can alter the past or the state at the measurement. -/
theorem shared (b i : Bool) : EqOn (P.x b false) (P.x b i) (Icc 0 T) := by
  cases i
  · exact fun _ _ => rfl
  · have hd := demand_load P.amp τ b
    exact prefix_eq P.init hd hd (P.sched false) (P.sched true) (P.sol b false) (P.sol b true)
      P.time (fun _ _ => rfl) P.same

theorem observation (b i : Bool) : P.x b i T 3 = P.reading b :=
  congrFun ((P.shared b i) (right_mem_Icc.mpr P.time.1)).symm 3

theorem unique (b i : Bool) {z : ℝ → State}
    (hz : Run p (load α τ b) (fixed (P.v i)) x₀ z) : EqOn z (P.x b i) horizon :=
  hz.unique (P.sol b i) (demand_load P.amp τ b) (P.sched i).policy P.init

/-- Robustness for any fixed binary decision function on a specified window. -/
def Robust (δ : ℝ) (choose : ℝ → Bool) (s u : ℝ) : Prop :=
  ∀ (b : Bool) (e : ℝ), |e| ≤ δ → Band (P.x b (choose (P.reading b + e))) s u

/-- Each continuation would meet its own target if given the correct bit. -/
def Assigned (s u : ℝ) : Prop := ∀ b, Band (P.x b b) s u

def D (i : Bool) (t : ℝ) : ℝ := P.x false i t 3 - P.x true i t 3

def rate (i : Bool) (t : ℝ) : ℝ :=
  rhs p (load α τ false) (fixed (P.v i)) t (P.x false i t) 3 +
    -1 * rhs p (load α τ true) (fixed (P.v i)) t (P.x true i t) 3

theorem balance (i : Bool) : Balance (P.D i) (P.rate i) := by
  unfold D rate
  simpa only [neg_one_mul, sub_eq_add_neg] using
    ((P.sol false i).toIntegralSolution.coord 3).add
      (((P.sol true i).toIntegralSolution.coord 3).mul (-1))

theorem physical (b i : Bool) : ∀ t ∈ horizon, Physical (P.x b i t) :=
  (P.sol b i).bounds (demand_load P.amp τ b) (P.sched i).policy P.init

theorem rate_eq (i : Bool) {t : ℝ} (ht : t ∈ horizon) :
    P.rate i t = removal p (load α τ true t) (P.x true i t 3) -
      (p.b + growth p (P.x true i t)) * P.D i t := by
  obtain ⟨hs, _, hE⟩ := common_upstream p (demand_load P.amp τ false) (P.sched i).policy
    (P.sol false i).toIntegralSolution (P.sol true i).toIntegralSolution
    (P.physical false i) (P.physical true i) t ht
  unfold rate
  rw [neg_one_mul, ← sub_eq_add_neg]
  exact gap_identity p _ _ _ _ hs hE

/-- The order follows from the equations, even outside the band. -/
theorem ordered (i : Bool) : ∀ t ∈ horizon, 0 ≤ P.D i t := by
  apply (P.balance i).nonneg
  · intro t ht neg
    rw [P.rate_eq i ht]
    exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos
        (by linarith [p.hb.1, (growth_bounds p (P.physical true i t ht)).1]) neg.le)
      (removal_bounds p ((demand_load P.amp τ true).2 t ht) (P.physical true i t ht 3).1).1)
  · unfold D
    rw [(P.sol false i).toIntegralSolution.start, (P.sol true i).toIntegralSolution.start]
    exact sub_nonneg.mpr le_rfl

theorem gap_nonneg : 0 ≤ P.gap := P.ordered false T P.time

/-- Sending both histories down one branch contradicts the shared-schedule obstruction. -/
theorem different (hs : s ≤ 4) (hu : 7 ≤ u) (h : P.Robust δ choose s u)
    {e f : ℝ} (he : |e| ≤ δ) (hf : |f| ≤ δ) :
    choose (P.reading false + e) ≠ choose (P.reading true + f) := by
  intro hc
  have h0 := h false e he
  rw [hc] at h0
  have h1 := h true f hf
  let i := choose (P.reading true + f)
  obtain ⟨t, ht, bad⟩ := incompatible p P.init P.amp P.arrival (P.sched i)
    (P.sol false i) (P.sol true i)
  have ht' := Icc_subset_Icc hs hu ht
  exact bad.elim (fun hbad => hbad (h0 t ht')) (fun hbad => hbad (h1 t ht'))

/-- At equality adversarial errors make exactly the same reading in both histories. -/
theorem separated (hs : s ≤ 4) (hu : 7 ≤ u) (h : P.Robust δ choose s u) :
    2 * δ < P.gap := by
  by_contra! hsmall
  have hpos := P.gap_nonneg
  have he : |-(P.gap / 2)| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hf : |P.gap / 2| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  apply P.different hs hu h he hf
  congr 1
  unfold gap
  ring

theorem zero_at {t : ℝ} (ht : t ∈ horizon) (hle : t ≤ τ) : P.D false t = 0 := by
  have eq := prefix_eq P.init (demand_load P.amp τ false) (demand_load P.amp τ true)
    (P.sched false) (P.sched false) (P.sol false false) (P.sol true false) ht
    (fun s hs => same_past α τ s (lt_of_lt_of_le hs.2 hle)) (fun _ _ => rfl)
  exact sub_eq_zero.mpr (congrFun (eq (right_mem_Icc.mpr ht.1)) 3)

/-- The state at the instant of the possible switch is still common. -/
theorem after_switch (hs : s ≤ 4) (hu : 7 ≤ u) (hδ : 0 ≤ δ)
    (h : P.Robust δ choose s u) : τ < T := by
  by_contra! hT
  have hzero : P.gap = 0 := P.zero_at P.time hT
  linarith [P.separated hs hu h]

/-- The precise admissible threshold interval for ties sent to the loaded branch. -/
theorem cutoff_iff (hs : s ≤ 4) (hu : 7 ≤ u) (hδ : 0 ≤ δ) :
    P.Robust δ (cutoff θ) s u ↔ P.Assigned s u ∧
      P.reading true + δ ≤ θ ∧ θ < P.reading false - δ := by
  constructor
  · intro h
    have he : |-δ| ≤ δ := by rw [abs_neg, abs_of_nonneg hδ]
    have hf : |δ| ≤ δ := by rw [abs_of_nonneg hδ]
    have sep := P.separated hs hu h
    unfold gap at sep
    have diff := P.different hs hu h he hf
    have left : P.reading true + δ ≤ θ := by
      by_contra! hlt
      have hlt' : θ < P.reading false + -δ := by linarith
      exact diff (by simp [cutoff, not_le.mpr hlt', not_le.mpr hlt])
    have right : θ < P.reading false + -δ := by
      by_contra! hle
      exact diff (by simp [cutoff, left, hle])
    refine ⟨?_, left, by linarith⟩
    intro b
    cases b
    · simpa only [cutoff, decide_eq_false (not_le.mpr right)] using h false (-δ) he
    · simpa only [cutoff, decide_eq_true left] using h true δ hf
  · rintro ⟨h, left, right⟩ b e he
    cases b
    · have hlt : θ < P.reading false + e := by linarith [(abs_le.mp he).1]
      simpa only [cutoff, decide_eq_false (not_le.mpr hlt)] using h false
    · have hle : P.reading true + e ≤ θ := by linarith [(abs_le.mp he).2]
      simpa only [cutoff, decide_eq_true hle] using h true

theorem midpoint_works (h : P.Assigned s u) (sep : 2 * δ < P.gap) :
    P.Robust δ (cutoff P.midpoint) s u := by
  intro b e he
  unfold gap at sep
  cases b
  · have hlt : P.midpoint < P.reading false + e := by
      unfold midpoint
      linarith [(abs_le.mp he).1]
    simpa only [cutoff, decide_eq_false (not_le.mpr hlt)] using h false
  · have hlt : P.reading true + e < P.midpoint := by
      unfold midpoint
      linarith [(abs_le.mp he).2]
    simpa only [cutoff, decide_eq_true hlt.le] using h true

/-- A sharp separation condition for any pair with the assigned branch labels. -/
theorem threshold_iff (hs : s ≤ 4) (hu : 7 ≤ u) (hδ : 0 ≤ δ) :
    (∃ θ, P.Robust δ (cutoff θ) s u) ↔ P.Assigned s u ∧ 2 * δ < P.gap := by
  constructor
  · rintro ⟨θ, h⟩
    exact ⟨((P.cutoff_iff hs hu hδ).mp h).1, P.separated hs hu h⟩
  · rintro ⟨ha, hg⟩
    exact ⟨P.midpoint, P.midpoint_works ha hg⟩

/-- Until the reading even the reference runs must track. -/
theorem prefix_band (hδ : 0 ≤ δ) (h : P.Robust δ choose s u)
    (b : Bool) {t : ℝ} (ht : t ∈ Icc s u) (ht' : t ∈ Icc 0 T) :
    P.x b false t 3 ∈ Icc (4 / 5) (6 / 5) := by
  let i := choose (P.reading b + 0)
  rw [P.shared b i ht']
  exact h b 0 (by simpa using hδ) t ht

/-- At or after the start of tracking the two readings fit inside a band of width 0.4. -/
theorem in_band (hδ : 0 ≤ δ) (h : P.Robust δ choose s u)
    (ht : T ∈ Icc s u) : P.gap ≤ 2 / 5 := by
  have hb := right_mem_Icc.mpr P.time.1
  unfold gap reading
  linarith [(P.prefix_band hδ h false ht hb).2, (P.prefix_band hδ h true ht hb).1]

end Trial
end
end OneBitLimits
