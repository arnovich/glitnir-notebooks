import SaltPulse.Passage
import SaltPulse.Limit

/-!
# From a finite overshoot to an asymptotic outcome

A run includes a finite elevated pulse and the entire response at the original
forcing. The terminal state of the pulse fixes the initial condition of the
release. Both stages use scaled time t = s/8, so one scaled unit spans eight original units.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory Filter
open scoped Topology

structure Run (T : ℝ) (q x y : ℝ → ℝ) : Prop where
  pulse : Pulse T q x
  after : After (x T) y

/-- Nondimensional freshwater input in the box equation. -/
def forcing (q : ℝ) : ℝ := 1/4 + q/64

/-- Nondimensional salinity on the reverse-flow branch at baseline. -/
def reversedSalt : ℝ := salt (Real.sqrt 31)

theorem reversedSalt_gt : 1 < reversedSalt := by
  unfold reversedSalt salt
  linarith [root_range.1]

variable {T i b k W R : ℝ} {x y q : ℝ → ℝ}

theorem salinity_ode (h : Evolution ocean i T q x) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T →
    HasDerivAt (salt ∘ x) (8*(forcing (q t) - salt (x t)*|1-salt (x t)|)) t := by
  filter_upwards [h.ode] with t ht hu
  have H := ((ht hu).div_const 8).const_add (1/2)
  change HasDerivAt (fun s => 1/2 + x s/8) _ t
  convert H using 1
  unfold forcing
  linarith only [ocean_field (x t) (q t)]

/-- Existence and uniqueness of both stages, even when the pulse has jumps. -/
theorem run_well_posed (hT : 0 ≤ W+R) (a : Admissible b k W R q) :
    ∃ x y, Run (W+R) q x y ∧
      ∀ u v, Run (W+R) q u v → EqOn x u (Icc 0 (W+R)) ∧ EqOn y v (Ici 0) := by
  obtain ⟨x,hx,ux⟩ := pulse_well_posed hT a
  have L := pulse_low hT (fun t ht => (sq_nonneg _).trans (a.bounds t ht).1) hx
    (W+R) ⟨hT,le_rfl⟩
  obtain ⟨y,hy,uy⟩ := continuation L
  refine ⟨x,y,⟨hx,hy⟩,?_⟩
  intro u v H
  have E := ux u H.pulse
  refine ⟨E,uy v ?_⟩
  rw [E ⟨hT,le_rfl⟩]
  exact H.after

private theorem salt_limit {p : ℝ} (h : Tendsto y atTop (𝓝 p)) :
    Tendsto (salt ∘ y) atTop (𝓝 (salt p)) :=
  (show Continuous salt by unfold salt; fun_prop).continuousAt.tendsto.comp h

/-- Touching the unstable equilibrium means staying there under the baseline input. -/
theorem Run.at_edge (h : Run T q x y) (e : x T = 1) :
    ∀ t : ℝ, 0 ≤ t → salt (y t) = 5/8 := by
  have A := h.after
  rw [e] at A
  intro t ht
  rw [limit_edge A t ht,salt]
  norm_num

theorem Run.recovers (h : Run T q x y) (l : -1 ≤ x T) (p : x T < 1) :
    Tendsto (salt ∘ y) atTop (𝓝 (3/8)) := by
  have Z := salt_limit (limit_low l p h.after)
  rwa [show salt (-1) = 3/8 by norm_num [salt]] at Z

theorem Run.reverses (h : Run T q x y) (p : 1 < x T) :
    Tendsto (salt ∘ y) atTop (𝓝 reversedSalt) :=
  salt_limit (limit_high p h.after)

theorem Run.reversal_iff (h : Run T q x y) (l : -1 ≤ x T) :
    Tendsto (salt ∘ y) atTop (𝓝 reversedSalt) ↔ 1 < x T := by
  refine ⟨?_,h.reverses⟩
  intro rev
  rcases lt_trichotomy (x T) 1 with p|p|p
  · have eq := tendsto_nhds_unique rev (h.recovers l p)
    linarith [reversedSalt_gt]
  · have E : Tendsto (salt ∘ y) atTop (𝓝 (5/8)) := by
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono
        fun t ht => (h.at_edge p t ht).symm)
    have eq := tendsto_nhds_unique rev E
    linarith [reversedSalt_gt]
  · exact p

/-- Reversal means convergence to the baseline state with negative transport. -/
def Reversal (T : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ x y, Run T q x y ∧ Tendsto (salt ∘ y) atTop (𝓝 reversedSalt)

theorem reversal_iff (hT : 0 ≤ W+R) (a : Admissible b k W R q)
    (p : Pulse (W+R) q x) :
    Reversal (W+R) q ↔ 1 < x (W+R) := by
  have L := pulse_low hT (fun t ht => (sq_nonneg _).trans (a.bounds t ht).1) p
    (W+R) ⟨hT,le_rfl⟩
  constructor
  · rintro ⟨u,v,H,V⟩
    obtain ⟨_,_,ux⟩ := pulse_well_posed hT a
    have e := ((ux x p).symm.trans (ux u H.pulse)) (show W+R ∈ Icc 0 (W+R) from ⟨hT,le_rfl⟩)
    rw [e] at L ⊢
    exact (H.reversal_iff L).mp V
  · intro E
    obtain ⟨v,hv,_⟩ := continuation L
    have H : Run (W+R) q x v := ⟨p,hv⟩
    exact ⟨x,v,H,H.reverses E⟩

/-- Sharp tests for eventual reversal with an explicitly quantified pulse shape. -/
theorem reversal_thresholds {c e : ℝ} (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hc : c ∈ Icc (0:ℝ) 1) (C : W = 2*(travel b 1 - travel b c))
    (he : e ∈ Icc (0:ℝ) 1) (E : W = 2*travel b e) :
    ((∃ q, Admissible b k W R q ∧ Reversal (W+R) q) ↔ 2*travel k c < R) ∧
    ((∀ q, Admissible b k W R q → Reversal (W+R) q) ↔ 2*(travel k 1 - travel k e) < R) := by
  have T := add_nonneg hw hr
  obtain ⟨_,A,_,B⟩ := full_thresholds hb hk hw hr hc C he E
  rw [← A,← B]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨q,a,r⟩
    obtain ⟨x,h,_⟩ := pulse_well_posed T a
    exact ⟨q,x,a,h,(reversal_iff T a h).mp r⟩
  · rintro ⟨q,x,a,h,r⟩
    exact ⟨q,a,(reversal_iff T a h).mpr r⟩
  · exact fun H q _ a h => (reversal_iff T a h).mp (H q a)
  · intro H q a
    obtain ⟨x,h,_⟩ := pulse_well_posed T a
    exact (reversal_iff T a h).mpr (H q x a h)

#print axioms run_well_posed
#print axioms reversal_thresholds
end SaltPulse
