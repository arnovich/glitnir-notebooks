import OneBit.Plan
import OneBit.Prefix

/-! # One decision from the observed state

Both continuations issue exactly the same commands before the reading.
Their states therefore agree through time T. This allows us to construct a
unique run for every measurement error, before asking whether the reply
correctly identifies the hidden load or achieves regulation.
-/

namespace OneBit
open MissingBit Set

/-- Only the measured metabolite determines the reply. The demand enters the plant. -/
def PolicyRun (p : Plant) (x₀ : State) (d : ℝ → ℝ) (s T H θ e : ℝ)
    (reply : Bool) (x : ℝ → State) : Prop :=
  readLow θ (x T 3) e = reply ∧ Run p d (fixed (branch s T H reply)) x₀ x

/-- Every allowed observation error yields one reply and one trajectory on the horizon.
The reply identifies the load, and the trajectory stays in the band from H to 25. -/
def Success (p : Plant) (x₀ : State) (α τ s T H θ δ : ℝ) : Prop :=
  ∀ (active : Bool) (e : ℝ), |e| ≤ δ →
    ∃ (reply : Bool) (x : ℝ → State),
      PolicyRun p x₀ (load α τ active) s T H θ e reply x ∧
      reply = active ∧ Band x H 25 ∧
      ∀ r y, PolicyRun p x₀ (load α τ active) s T H θ e r y →
        reply = r ∧ EqOn x y horizon

/-- For the same demand, the choice of continuation cannot alter the state at T. -/
theorem branch_prefix {p : Plant} {x₀ : State} {d : ℝ → ℝ} {s T H : ℝ}
    {a b : Bool} {x y : ℝ → State} (hi : Initial x₀) (hd : Demand d) (ht : T ∈ horizon)
    (hx : Run p d (fixed (branch s T H a)) x₀ x)
    (hy : Run p d (fixed (branch s T H b)) x₀ y) : EqOn x y (Icc 0 T) := by
  apply prefix_eq hi hd (branch_schedule s T H a) (branch_schedule s T H b) hx hy ht
  intro t h
  cases a <;> cases b <;> simp [branch, rest, h.2]

/-- The state used by the comparator equals the one obtained by continuing the pulse. -/
private theorem reading_eq {p : Plant} {x₀ : State} {d : ℝ → ℝ} {s T H : ℝ}
    {a : Bool} {x z : ℝ → State} (hi : Initial x₀) (hd : Demand d) (ht : T ∈ horizon)
    (hx : Run p d (fixed (branch s T H a)) x₀ x)
    (hz : Run p d (fixed (pulse s)) x₀ z) : x T 3 = z T 3 :=
  congrFun (branch_prefix (b := true) hi hd ht hx hz (right_mem_Icc.mpr ht.1)) 3

/-- Existence and uniqueness hold for any demand and any error, including a threshold tie. -/
theorem policy_well_posed {p : Plant} {x₀ : State} {d : ℝ → ℝ} {s T H θ e : ℝ}
    (hi : Initial x₀) (hd : Demand d) (ht : T ∈ horizon) :
    ∃ (reply : Bool) (x : ℝ → State), PolicyRun p x₀ d s T H θ e reply x ∧
      ∀ r y, PolicyRun p x₀ d s T H θ e r y → reply = r ∧ EqOn x y horizon := by
  obtain ⟨z, hz, _⟩ := well_posed p hd (pulse_schedule s).policy hi
  let reply := readLow θ (z T 3) e
  obtain ⟨x, hx, unique⟩ := well_posed p hd (branch_schedule s T H reply).policy hi
  refine ⟨reply, x, ⟨?_, hx⟩, ?_⟩
  · rw [reading_eq hi hd ht hx hz]
  · intro r y hy
    have hr : reply = r := by
      unfold reply
      rw [← reading_eq hi hd ht hy.2 hz]
      exact hy.1
    subst r
    exact ⟨rfl, unique y hy.2⟩

/-- Detection under the common pulse and tracking on each correct continuation suffice. -/
theorem success_of_detect_track {p : Plant} {x₀ : State} {α τ s T H θ δ : ℝ}
    (hi : Initial x₀) (hd : ∀ active, Demand (load α τ active)) (ht : T ∈ horizon)
    (detect : ∀ (active : Bool) (x : ℝ → State),
      Run p (load α τ active) (fixed (pulse s)) x₀ x →
        ∀ e : ℝ, |e| ≤ δ → readLow θ (x T 3) e = active)
    (track : ∀ (active : Bool) (x : ℝ → State),
      Run p (load α τ active) (fixed (branch s T H active)) x₀ x → Band x H 25) :
    Success p x₀ α τ s T H θ δ := by
  intro active e he
  obtain ⟨reply, x, hx, unique⟩ :=
    policy_well_posed (p := p) (s := s) (H := H) (θ := θ) (e := e) hi (hd active) ht
  obtain ⟨z, hz, _⟩ := well_posed p (hd active) (pulse_schedule s).policy hi
  have hit : reply = active := by
    rw [← hx.1, reading_eq hi (hd active) ht hx.2 hz]
    exact detect active z hz e he
  refine ⟨reply, x, hx, hit, track active x ?_, unique⟩
  simpa only [hit] using hx.2

end OneBit
