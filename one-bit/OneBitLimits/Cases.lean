import OneBitLimits.Tradeoff
import OneBitLimits.Deadline

/-! # Two admissible test cases

They test different universal claims. Strong linear removal makes the
deadline difficult. The weakest step with saturation limits separability.
All schedule choices and decision functions may depend on the known data.
-/

namespace OneBitLimits
open MissingBit Set
noncomputable section

def instancePlant (saturation : Bool) : Plant where
  a := 99 / 100
  b := 101 / 100
  decay := 202 / 25
  rate := 51 / 1000
  loss := 0
  burden := 19 / 100
  scale := 1
  power := 2
  k := if saturation then 1 / 20 else 0
  ha := by norm_num
  hb := by norm_num
  hdecay := by norm_num
  hrate := by norm_num
  hloss := by norm_num
  hburden := by norm_num
  hscale := by norm_num
  hpower := by norm_num
  hk := by cases saturation <;> norm_num

def startState : State := ![9 / 10, 1 / 10, 1, 3 / 5]

theorem start_admitted : Initial startState := by constructor <;> norm_num [startState]

/-- At fixed known data, a precommitted pair and one binary decision must handle both bits
and all errors. This allows even decision rules more general than thresholds. -/
def Feasible (p : Plant) (x₀ : State) (α τ T δ s : ℝ) : Prop :=
  ∃ (P : Trial p x₀ α τ T) (choose : ℝ → Bool), P.Robust δ choose s 25

/-- Uniform sampling time and radius. The decision and schedules may use the known data. -/
def Uniform (T δ s : ℝ) : Prop :=
  ∀ (p : Plant) (x₀ : State), Initial x₀ → ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100),
    ∀ τ ∈ Icc (1 : ℝ) 2, Feasible p x₀ α τ T δ s

/-- Even the sampling time may be selected separately for each set of known data. -/
def AdaptiveTime (δ s : ℝ) : Prop :=
  ∀ (p : Plant) (x₀ : State), Initial x₀ → ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100),
    ∀ τ ∈ Icc (1 : ℝ) 2, ∃ T, Feasible p x₀ α τ T δ s

variable {p : Plant} {x₀ : State} {α τ T δ s : ℝ} {choose : ℝ → Bool}

theorem Uniform.adaptive (h : Uniform T δ s) : AdaptiveTime δ s :=
  fun p x₀ hi α ha τ ht => ⟨T, h p x₀ hi α ha τ ht⟩

/-- Arbitrary decisions may relabel the two time schedules. -/
theorem Trial.same_before (P : Trial p x₀ α τ T) (i j : Bool) {L : ℝ} (hle : L ≤ T) :
    EqOn (P.v i) (P.v j) (Ico 0 L) := by
  have eq := P.same.mono (Ico_subset_Ico le_rfl hle)
  cases i <;> cases j
  · exact fun _ _ => rfl
  · exact eq
  · exact eq.symm
  · exact fun _ _ => rfl

theorem Trial.selected (P : Trial p x₀ α τ T) (hδ : 0 ≤ δ)
    (h : P.Robust δ choose s 25) (hs : s ≤ 25) (b : Bool) :
    P.x b (choose (P.reading b)) s 3 ∈ Icc (4 / 5) (6 / 5) := by
  simpa only [add_zero] using h b 0 (by simpa using hδ) s (left_mem_Icc.mpr hs)

/-- For one allowed case, observing at 3.97 or later is already too late. -/
theorem latest_linear (hδ : 0 ≤ δ)
    (h : Feasible (instancePlant false) startState (101 / 100) 1 T δ 4) :
    T < 397 / 100 := by
  obtain ⟨P, f, h⟩ := h
  by_contra! hle
  exact deadline rfl rfl rfl rfl P.init (P.sched _) (P.sched _)
    (P.sol false _) (P.sol true _) (P.same_before _ _ hle)
    (P.selected hδ h (by norm_num) false).2 (P.selected hδ h (by norm_num) true).1

theorem latest_linear_early (hδ : 0 ≤ δ)
    (h : Feasible (instancePlant false) startState (101 / 100) 1 T δ 3) :
    T < 2991 / 1000 := by
  obtain ⟨P, f, h⟩ := h
  by_contra! hle
  exact deadline_early rfl rfl rfl rfl P.init (P.sched _) (P.sched _)
    (P.sol false _) (P.sol true _) rfl (P.same_before _ _ hle)
    (P.selected hδ h (by norm_num) false).2 (P.selected hδ h (by norm_num) true).1

/-- A fixed time must follow the latest possible step and allow enough time for action. -/
theorem latest (hδ : 0 ≤ δ) (h : Uniform T δ 4) : 2 < T ∧ T < 397 / 100 := by
  have late := h (instancePlant true) startState start_admitted (1881 / 2000) (by norm_num)
    2 (by norm_num)
  obtain ⟨P, f, hr⟩ := late
  exact ⟨P.after_switch le_rfl (by norm_num) hδ hr, latest_linear hδ
    (h (instancePlant false) startState start_admitted _ (by norm_num) _ (by norm_num))⟩

theorem latest_early (hδ : 0 ≤ δ) (h : Uniform T δ 3) : 2 < T ∧ T < 2991 / 1000 := by
  obtain ⟨P, f, hr⟩ := h (instancePlant true) startState start_admitted (1881 / 2000)
    (by norm_num) 2 (by norm_num)
  exact ⟨P.after_switch (by norm_num) (by norm_num) hδ hr, latest_linear_early hδ
    (h (instancePlant false) startState start_admitted _ (by norm_num) _ (by norm_num))⟩

end
end OneBitLimits
